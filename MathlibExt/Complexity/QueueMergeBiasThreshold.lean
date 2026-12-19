/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Filter Topology

-- Interpretation (not part of the statement). Two queues hold five tasks each. While both
-- are nonempty, choose a queue independently using a fixed coin; after exhaustion drain the
-- survivor. At the start choose a squared bias $z$ in $[0,1]$ at random and an independent fair
-- orientation, so the coin selects the first queue with chance $(1\pm\sqrt z)/2$. A given output
-- word whose final run has length five needs five like choices; one whose final run has length
-- one needs nine choices of opposite multiplicities. Averaged over orientations, their
-- probabilities are $H(z)/32$ and $D(z)/512$, so their ratio is $16\,E[H]/E[D]$. O'Donnell's
-- Definition 8.1 covers independent choices with a full-support law, so $z<1$; the
-- deterministic coins ($z=1$) of the extremal mixture fall outside it.

/-- **Mixing the endpoints minimizes a ratio of means exactly when the mean is at least one
fifth.** Let $H(z)=1+10z+5z^2$ and $D(z)=(1-z)^4$. Fix $m$ with $0<m<1$ and set
$R=(1+15m)/(1-m)$. A finite mixture with mean $m$ consists of finitely many points
$z_i\in[0,1]$ with positive weights $w_i$ such that $\sum_i w_i=1$ and $\sum_i w_iz_i=m$; its
ratio is $\sum_i w_iH(z_i)/\sum_i w_iD(z_i)$. The mixture with weight $1-m$ at $0$ and weight
$m$ at $1$ is a finite mixture with mean $m$, and its ratio is $R$. Every finite mixture with
mean $m$ has ratio at least $R$ if and only if $m\ge1/5$. When $m\ge1/5$, a finite mixture
with mean $m$ has ratio exactly $R$ if and only if every $z_i$ is $0$ or $1$. When $m<1/5$,
there is $a$ with $m<a<1$ such that the mixture with weight $1-m/a$ at $0$ and weight $m/a$ at
$a$ is a finite mixture with mean $m$ whose ratio is strictly less than $R$.

Source: proved here. In the queue-merger reading of this result, the queue choices are
independent conditional on the bias, as in R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Definition 8.1, p. 207. -/
theorem queue_merge_bias_threshold (m : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1) :
    let H := fun z : ℝ => 1+10*z+5*z^2; let D := fun z : ℝ => (1-z)^4
    let R := (1+15*m)/(1-m)
    let cost := fun {I : Type} [Fintype I] (w z : I → ℝ) => (∑ i,w i*H (z i))/(∑ i,w i*D (z i))
    let valid := fun {I : Type} [Fintype I] (w z : I → ℝ) => (∀ i,0<w i ∧ z i∈Icc (0:ℝ) 1) ∧
      (∑ i,w i)=1 ∧ (∑ i,w i*z i)=m
    (valid ![1-m,m] ![0,1] ∧ cost ![1-m,m] ![0,1]=R) ∧
      (1/5≤m ↔ ∀ {I : Type} [Fintype I] (w z : I → ℝ),valid w z → R≤cost w z) ∧
      (1/5≤m → ∀ {I : Type} [Fintype I] (w z : I → ℝ),valid w z →
        (cost w z=R ↔ ∀ i,z i=0 ∨ z i=1)) ∧
      (m<1/5 → ∃ a∈Ioo m 1,let w : Fin 2 → ℝ := ![1-m/a,m/a]; let z : Fin 2 → ℝ := ![0,a]
        valid w z ∧ cost w z<R) := by
  classical
  intro H D R cost valid
  have pm := hm.1; have um := hm.2; have pos : 0<1-m := sub_pos.mpr um
  have id : R*(1-m)=1+15*m := div_mul_cancel₀ _ pos.ne'
  have rp : 0<R := div_pos (by linarith) pos
  let K := fun z : ℝ => z*(1-z)*(R*(3-3*z+z^2)-5)
  have decomp z : H z-R*D z=(1+15*z-R*(1-z))+K z := by dsimp only [H,D,K]; ring
  have mass {I : Type} [Fintype I] (w z : I → ℝ) (v : valid w z) :
      (∑ i,w i*H (z i))-R*(∑ i,w i*D (z i))=∑ i,w i*K (z i) := by
    have h i : w i*H (z i)-R*(w i*D (z i))=w i*(1-R)+(15+R)*(w i*z i)+w i*K (z i) := by
      linear_combination w i*decomp (z i)
    have e := sum_congr (s₁:=univ) rfl (fun i _ => h i)
    rw [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_mul,v.2.1,v.2.2] at e
    linarith only [id,e]
  have den {I : Type} [Fintype I] (w z : I → ℝ) (v : valid w z) : 0<∑ i,w i*D (z i) := by
    obtain ⟨j,lt⟩ : ∃ j,z j<1 := by
      by_contra! no; have eq i : z i=1 := le_antisymm (v.1 i).2.2 (no i)
      have e := v.2.2; simp only [eq,mul_one,v.2.1] at e; linarith
    exact (mul_pos (v.1 j).1 (pow_pos (sub_pos.mpr lt) 4)).trans_le
      (single_le_sum (fun i _ => mul_nonneg (v.1 i).1.le
        (pow_nonneg (sub_nonneg.mpr (v.1 i).2.2) 4))
        (mem_univ j))
  have upper (big : 1/5≤m) {I : Type} [Fintype I] (w z : I → ℝ) (v : valid w z) :
      R≤cost w z ∧ (cost w z=R ↔ ∀ i,z i=0 ∨ z i=1) := by
    have high : 5≤R := (le_div_iff₀ pos).mpr (by linarith)
    have strictK x (lo : 0<x) (hi : x<1) : 0<K x := by
      apply mul_pos (mul_pos lo (sub_pos.mpr hi))
      have e := mul_pos (sub_pos.mpr hi) (show 0<2-x by linarith)
      nlinarith only [high,mul_pos rp e]
    have good i : 0≤K (z i) ∧ (K (z i)=0 ↔ z i=0 ∨ z i=1) := by
      rcases eq_or_lt_of_le (v.1 i).2.1 with e|e
      · simp [K,←e]
      rcases eq_or_lt_of_le (v.1 i).2.2 with f|f
      · simp [K,f]
      exact ⟨(strictK _ e f).le,iff_of_false (strictK _ e f).ne' (not_or.mpr ⟨e.ne',f.ne⟩)⟩
    have nn i := mul_nonneg (v.1 i).1.le (good i).1; have h := mass w z v
    constructor
    · apply (le_div_iff₀ (den w z v)).mpr
      linarith only [h,sum_nonneg (s:=univ) (fun i _ => nn i)]
    · change ((∑ i,w i*H (z i))/(∑ i,w i*D (z i))=R) ↔ _
      rw [div_eq_iff (den w z v).ne']; constructor
      · intro e i; have zero : (∑ j,w j*K (z j))=0 := by linarith only [e,h]
        have term := single_le_sum (s:=univ) (fun j _ => nn j) (mem_univ i); rw [zero] at term
        exact (good i).2.mp ((mul_eq_zero.mp (le_antisymm term (nn i))).resolve_left (v.1 i).1.ne')
      · intro supp; have all i := (good i).2.mpr (supp i)
        simp only [all,mul_zero,sum_const_zero] at h
        linarith only [h]
  have better (low : m<1/5) : ∃ a∈Ioo m 1,
      valid ![1-m/a,m/a] ![0,a] ∧ cost ![1-m/a,m/a] ![0,a]<R := by
    have hR : R<5 := (div_lt_iff₀ pos).mpr (by linarith)
    have con : ContinuousAt (fun x : ℝ => R*(3-3*x+x^2)) 1 := by fun_prop
    have ev := (con.eventually_lt continuousAt_const (show R*(3-3*(1:ℝ)+1^2)<5 by linarith)).and
      (eventually_gt_nhds um)
    have left : ∀ᶠ x : ℝ in 𝓝[<] 1,x<1 := self_mem_nhdsWithin
    obtain ⟨a,⟨neg,ma⟩,a1⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and left).exists
    have a0 := pm.trans ma; have q := div_pos pm a0; have u := (div_lt_one a0).mpr ma
    let w : Fin 2 → ℝ := ![1-m/a,m/a]; let z : Fin 2 → ℝ := ![0,a]
    have v : valid w z := by
      refine ⟨?_,?_,?_⟩
      · intro i; fin_cases i
        · exact ⟨sub_pos.mpr u,le_rfl,by change (0:ℝ)≤1; norm_num⟩
        · exact ⟨q,a0.le,a1.le⟩
      · simp [w,Fin.sum_univ_two]
      · simp [w,z,Fin.sum_univ_two,a0.ne']
    refine ⟨a,⟨ma,a1⟩,v,?_⟩; apply (div_lt_iff₀ (den w z v)).mpr
    have h := mass w z v
    have k : K a<0 := mul_neg_of_pos_of_neg (mul_pos a0 (sub_pos.mpr a1)) (sub_neg.mpr neg)
    have z0 : K 0=0 := by simp [K];
    have s : (∑ i,w i*K (z i))<0 := by
      simpa [w,z,Fin.sum_univ_two,z0] using mul_neg_of_pos_of_neg q k
    linarith only [s,h]
  refine ⟨?_,⟨fun b _ _ w z v => (upper b w z v).1,?_⟩,fun h _ _ w z v => (upper h w z v).2,better⟩
  · constructor
    · refine ⟨?_,?_,?_⟩
      · intro i; fin_cases i <;> simp [Set.mem_Icc] <;> linarith
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two]
    · dsimp only [cost,H,D,R]; simp [Fin.sum_univ_two]; ring
  · intro all; by_contra! h; obtain ⟨a,_,v,cheap⟩ := better h; exact cheap.not_ge (all _ _ v)

end MathlibExt.Probability
