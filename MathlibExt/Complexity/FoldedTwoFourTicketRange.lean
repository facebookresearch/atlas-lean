/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem foldedRise (x y h : ℝ) (x0 : 0 ≤ x) (xy : x < y) (y1 : y ≤ 1)
    (h1 : h ≤ 1 + 6 * x + x ^ 2) :
    1+x-h*x*(1+x)/(1+6*x+x^2)<1+y-h*y*(1+y)/(1+6*y+y^2) := by
  let D := fun z : ℝ => 1+6*z+z^2
  let G := fun z => 1+z-h*z*(1+z)/D z
  change G x<G y
  have dx : 0<D x := by dsimp [D]; positivity
  have dy : 0<D y := by dsimp [D]; positivity [x0.trans xy.le]
  let K := 1+x+y+5*x*y
  have pk : 0<K := by dsimp [K]; positivity [x0.trans xy.le]
  have gap : K<D y := by
    dsimp only [K,D]; nlinarith only [mul_pos (sub_pos.mpr xy)
      (show 0<1+5*y by linarith only [x0,xy]),mul_nonneg (x0.trans xy.le) (sub_nonneg.mpr y1)]
  have z : h*K<D x*D y := (mul_le_mul_of_nonneg_right h1 pk.le).trans_lt
    (mul_lt_mul_of_pos_left gap dx)
  have id : (G y-G x)*(D x*D y)=(y-x)*(D x*D y-h*K) := by
    dsimp only [G]; field_simp [dx.ne',dy.ne']; dsimp only [D,K]; ring
  exact sub_pos.mp (pos_of_mul_pos_left (id ▸ mul_pos (sub_pos.mpr xy) (sub_pos.mpr z))
    (mul_pos dx dy).le)

/-- **An unoriented two-or-four ticket split has a sharp, partly flat histogram boundary.**
A hidden panel contains four tickets with probability $w$ and two otherwise. Each goes
independently to one side with the same unknown bias. Neither the panel size nor the name
of the larger side survives: observe the absolute size difference. Let $h$ be eight times
the probability of difference four, and $y$ twice that of difference two. For any real
$0\le h\le8$ set $l=\max(0,\sqrt{8+h}-3)$. The exact possible range of $y$ is closed,
with upper bound $2-h/4$ and lower bound $1$ if $h\le1$, otherwise $1-l^2$. For every
feasible histogram the four-ticket fraction and squared side imbalance are unique in the
closed unit interval. Fair splits, deterministic sides and absent panel sizes are allowed;
the orientation of the split is not recovered.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite independent draws. The folded
split histogram and its boundary are derived here. -/
theorem folded_two_four_ticket_range (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 8) :
    let D := fun b : ℝ => 1+6*b+b^2
    let l := max 0 (Real.sqrt (8+h)-3)
    let low := if h≤1 then 1 else 1-l^2
    let fit := fun y b w : ℝ => b∈Icc (0:ℝ) 1 ∧ w∈Icc (0:ℝ) 1 ∧
      w*D b=h ∧ (1+b)*(1-w*b)=y
    (∀ y : ℝ,(∃ b w,fit y b w) ↔ y∈Icc low (2-h/4)) ∧
      ∀ y b w B W,fit y b w → fit y B W → b=B ∧ w=W := by
  intro D l low fit; let G := fun b => 1+b-h*b*(1+b)/D b
  have rt := Real.sqrt_nonneg (8+h)
  have sq := Real.sq_sqrt (show 0≤8+h by linarith only [hh.1])
  have criterion b (b0 : 0≤b) : h≤D b ↔ l≤b := by
    dsimp only [D,l]; rw [max_le_iff]; constructor
    · intro he; refine ⟨b0,?_⟩; by_contra! bnd
      have := mul_self_lt_mul_self (show 0≤b+3 by linarith only [b0])
        (show b+3<Real.sqrt (8+h) by linarith only [bnd]); nlinarith only [this,he,sq]
    · rintro ⟨_,hb⟩; have := mul_self_le_mul_self rt (show Real.sqrt (8+h)≤b+3 by linarith)
      nlinarith only [this,sq]
  have l0 : 0≤l := le_max_left ..
  have l1 : l≤1 := (criterion 1 (by norm_num)).mp (by dsimp [D]; linarith only [hh.2])
  have plus b (b0 : 0≤b) : 0<D b := by dsimp [D]; positivity
  have graph y b w : fit y b w ↔ b∈Icc l 1 ∧ w=h/D b ∧ y=G b := by
    constructor
    · rintro ⟨pb,pw,hw,hy⟩; have wb := (eq_div_iff (plus b pb.1).ne').mpr hw
      have le : h≤D b := by rw [←hw]; exact mul_le_of_le_one_left (plus b pb.1).le pw.2
      refine ⟨⟨(criterion _ pb.1).mp le,pb.2⟩,wb,?_⟩; dsimp only [G]; rw [←hy,wb]; ring
    · rintro ⟨⟨lb,b1⟩,rfl,rfl⟩; have pb := l0.trans lb; have nz := (plus _ pb).ne'
      exact ⟨⟨pb,b1⟩,⟨div_nonneg hh.1 (plus _ pb).le,(div_le_one (plus _ pb)).mpr
        ((criterion _ pb).mpr lb)⟩,div_mul_cancel₀ _ nz,by dsimp only [G]; ring⟩
  have inc : StrictMonoOn G (Icc l 1) := by
    intro x hx y hy xy; exact foldedRise x y h (l0.trans hx.1) xy hy.2
      ((criterion x (l0.trans hx.1)).mpr hx.1)
  have endval : G 1=2-h/4 := by dsimp only [G,D]; ring
  have start : G l=low := by
    by_cases e : h≤1
    · have eq : l=0 := le_antisymm ((criterion 0 le_rfl).mp (by simpa [D] using e)) l0
      simp only [low,ite_eq_left e,eq,G]; ring
    · have r : 3<Real.sqrt (8+h) := by
        by_contra! le; nlinarith only [sq,mul_self_le_mul_self rt le,lt_of_not_ge e]
      have eq : l=Real.sqrt (8+h)-3 := max_eq_right (by linarith)
      have dl : D l=h := by dsimp only [D]; rw [eq]; nlinarith only [sq]
      dsimp only [G,low]; rw [ite_eq_right e,←dl]; field_simp [(plus l l0).ne']; ring
  constructor
  · intro y; constructor
    · rintro ⟨b,w,e⟩; obtain ⟨sb,_,rfl⟩ := (graph _ _ _).mp e; rw [←start,←endval]
      exact ⟨inc.monotoneOn ⟨le_rfl,l1⟩ sb sb.1,inc.monotoneOn sb ⟨l1,le_rfl⟩ sb.2⟩
    · intro yb; rw [←start,←endval] at yb
      have cont : ContinuousOn G (Icc l 1) := by dsimp only [G,D]; fun_prop (disch :=
        intro b hb; exact (plus b (l0.trans hb.1)).ne')
      obtain ⟨b,hb,v⟩ := intermediate_value_Icc l1 cont yb
      exact ⟨b,h/D b,(graph _ _ _).mpr ⟨hb,rfl,v.symm⟩⟩
  · intro y b w B W a c; obtain ⟨pb,ew,ey⟩ := (graph _ _ _).mp a
    obtain ⟨pB,eW,eY⟩ := (graph _ _ _).mp c; have eq := inc.injOn pb pB (ey.symm.trans eY)
    exact ⟨eq,by rw [ew,eW,eq]⟩

end MathlibExt.Probability
