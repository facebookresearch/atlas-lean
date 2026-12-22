/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Anchor-sharing introduces two interior contest models over a whole covariance interval.**
Choose two independent binary contestants from a population with unknown positive odds $x$.
On a mismatch select the positive outcome with an unknown probability strictly between zero
and one. Fix any positive real odds $d$ for the selected outcome. At those odds the feasible
population odds satisfy $x^2<d(1+2x)$ and $d<x^2+2x$. Two conditionally independent contests
sharing one contestant have covariance proportional to $H(x)=(x^2+d)^2/[x(1+x)^2]$.
Its unique minimum over all positive odds is strictly feasible and attained at the positive
solution of $t^3+3t^2=d(3t+1)$. Every covariance in an interval just above the minimum fits
both a smaller and a larger strictly feasible population, not just two boundary decoders.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies iid coordinates on a finite alphabet
with positive masses. The shared-anchor moment transition is proved here. -/
theorem shared_anchor_contest_turn (d : ℝ) (pd : 0 < d) :
    let H := fun x : ℝ => (x^2+d)^2/(x*(1+x)^2)
    let ok := fun x : ℝ => 0<x ∧ x^2<d*(1+2*x) ∧ d<x^2+2*x
    ∃ t : ℝ,ok t ∧ t^3+3*t^2=d*(3*t+1) ∧
      (∀ x>0,H t≤H x ∧ (H t=H x ↔ x=t)) ∧
        ∃ h>H t,∀ y∈Ioc (H t) h,∃ l r,ok l ∧ ok r ∧ l<t ∧ t<r ∧ H l=y ∧ H r=y := by
  intro H ok; let P := fun x : ℝ => x^3+3*x^2-d*(3*x+1)
  let top := d+3; have pt : 0<top := by dsimp only [top]; positivity
  have first : P 0<0 := by dsimp only [P]; linarith only [pd]
  have last : 0<P top := by dsimp only [P,top]; nlinarith only [pd,pow_pos pd 3,sq_nonneg d]
  obtain ⟨t,pos,eq⟩ := intermediate_value_Icc pt.le (f := P) (by dsimp only [P]; fun_prop)
    (show (0:ℝ)∈Icc (P 0) (P top) from ⟨first.le,last.le⟩)
  have tp := lt_of_le_of_ne pos.1 (fun e => first.ne (e ▸ eq))
  have root : t^3+3*t^2=d*(3*t+1) := sub_eq_zero.mp eq
  have den : 0<3*t+1 := by positivity
  have od : d=(t^3+3*t^2)/(3*t+1) := (eq_div_iff den.ne').mpr root.symm
  have feas : ok t := by
    refine ⟨tp,?_,?_⟩
    · apply (mul_lt_mul_iff_left₀ den).mp
      nlinarith only [root,mul_pos (pow_pos tp 2) (sq_pos_of_pos (add_pos tp zero_lt_one)),
        show (d*(1+2*t))*(3*t+1)=(1+2*t)*(t^3+3*t^2) by rw [root]; ring]
    · apply (mul_lt_mul_iff_left₀ den).mp
      nlinarith only [root,mul_pos tp (sq_pos_of_pos (add_pos tp zero_lt_one))]
  have value : H t=16*t^3/(3*t+1)^2 := by
    dsimp only [H]; rw [od]; field_simp [den.ne',tp.ne',(by positivity : 1+t≠0)]; ring
  have bound x (px : 0<x) (ne : x≠t) : H t<H x := by
    rw [value]; dsimp only [H]; rw [od]
    apply (div_lt_div_iff₀ (sq_pos_of_pos den) (by positivity)).mpr
    have id : (x^2+(t^3+3*t^2)/(3*t+1))^2*(3*t+1)^2=
        (x^2*(3*t+1)+(t^3+3*t^2))^2 := by field_simp [den.ne']
    rw [id]
    have price : 0<(x-t)^2*((3*t+1)^2*x^2+2*t*(t^2+6*t+1)*x+t^2*(t+3)^2) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity)
    nlinarith only [price]
  refine ⟨t,feas,root,?_,?_⟩
  · intro x px; by_cases eq : x=t
    · simp [eq]
    · exact ⟨(bound x px eq).le,iff_of_false (bound x px eq).ne eq⟩
  · have op : IsOpen {x | ok x} := by
      change IsOpen ({x : ℝ | 0<x} ∩ ({x : ℝ | x^2<d*(1+2*x)} ∩ {x : ℝ | d<x^2+2*x}))
      exact isOpen_Ioi.inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop)))
    obtain ⟨eps,pe,ball⟩ := Metric.isOpen_iff.mp op t feas
    let r := eps/2; have pr : 0<r := half_pos pe
    let l := t-r; let u := t+r; have left : l<t := sub_lt_self _ pr
    have right : t<u := lt_add_of_pos_right _ pr
    have all x (hx : x∈Icc l u) : ok x := by
      apply ball; rw [Metric.mem_ball,Real.dist_eq,abs_lt]; dsimp only [l,u,r] at hx ⊢
      constructor <;> linarith only [hx.1,hx.2,pe]
    have fl := all l ⟨le_rfl,left.le.trans right.le⟩
    have fu := all u ⟨left.le.trans right.le,le_rfl⟩
    have cont : ContinuousOn H (Icc l u) := by
      dsimp only [H]; apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx; have p := (all x hx).1; positivity
    let h := min (H l) (H u)
    refine ⟨h,lt_min (bound _ fl.1 left.ne) (bound _ fu.1 right.ne'),?_⟩
    intro y hy
    have lo : y≤H l := hy.2.trans (min_le_left ..); have hi : y≤H u := hy.2.trans (min_le_right ..)
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' left.le
      (cont.mono (Icc_subset_Icc_right right.le)) (show y∈Icc (H t) (H l) from ⟨hy.1.le,lo⟩)
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc right.le
      (cont.mono (Icc_subset_Icc_left left.le)) (show y∈Icc (H t) (H u) from ⟨hy.1.le,hi⟩)
    exact ⟨v,w,all _ ⟨hv.1,hv.2.trans right.le⟩,all _ ⟨left.le.trans hw.1,hw.2⟩,
      lt_of_le_of_ne hv.2 (fun e => hy.1.ne (e ▸ ev)),
      lt_of_le_of_ne hw.1 (fun e => hy.1.ne (e ▸ ew)),ev,ew⟩

end MathlibExt.Probability
