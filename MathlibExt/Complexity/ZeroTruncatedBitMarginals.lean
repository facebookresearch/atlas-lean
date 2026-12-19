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
open Finset Set
open scoped BigOperators

/-- **Zero-truncated singleton marginals identify independent bit biases.**
At least two independent bits have strictly interior success chances. Keep only
observations with a success somewhere and report each bit's conditional success rate.
A prescribed vector of interior reports is realizable precisely when its sum exceeds
one. If realizable, both the original biases and the retention probability are unique.
The latter is the unique interior $z$ with $1-\prod_i(1-zm_i)=z$, and the original
bias of bit $i$ is $zm_i$. This concerns marginal reports, not the law of a sole winner.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, sets up bits with coordinate-specific interior
product biases. Reconstruction from marginals conditioned on at least one success is proved
here. -/
theorem zero_truncated_bit_marginals (n : ℕ) (m : Fin (n + 2) → ℝ)
    (hm : ∀ i, m i ∈ Ioo (0 : ℝ) 1) :
    let keep := fun p : Fin (n + 2) → ℝ => 1-∏ i, (1-p i)
    let fit := fun p => (∀ i,p i∈Ioo (0:ℝ) 1) ∧ ∀ i,p i/keep p=m i
    let root := fun z : ℝ => z∈Ioo (0:ℝ) 1 ∧ keep (fun i => z*m i)=z
    ((∃ p,fit p) ↔ 1<∑ i,m i) ∧ (1<∑ i,m i → ∃! z,root z) ∧
      ∀ z,root z → fit (fun i => z*m i) ∧ ∀ p,fit p → p=fun i => z*m i := by
  classical
  intro keep fit root
  let M (i : ℕ) := m (Fin.ofNat (n+2) i)
  let pref (z : ℝ) (i : ℕ) := ∏ j∈range i,(1-z*M j)
  let G := fun z : ℝ => ∑ i∈range (n+2),M i*pref z i
  have hp i : 0<M i := (hm _).1
  have small i : M i<1 := (hm _).2
  have diff k z : 1-pref z k=z*∑ i∈range k,M i*pref z i := by
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      rw [sum_range_succ,show pref z (k+1)=pref z k*(1-z*M k) from prod_range_succ ..]
      linarith only [ih]
  have factor z : keep (fun i => z*m i)=z*G z := by
    have e := diff (n+2) z; dsimp only [keep,G,pref] at *; rw [prod_range] at e
    simpa [M,Fin.ofNat, Nat.mod_eq_of_lt] using e
  have continuous : Continuous G := by dsimp only [G,pref]; fun_prop
  have ends : G 0=∑ i,m i := by
    dsimp only [G,pref]; simp [M,sum_range]
  have low : G 1<1 := by
    have e := factor 1; simp only [one_mul] at e; dsimp only [keep] at e
    have z := prod_pos (s := (univ : Finset (Fin (n + 2)))) (fun i _ => sub_pos.mpr (hm i).2)
    linarith only [e,z]
  have mono : StrictAntiOn G (Icc 0 1) := by
    intro x hx y hy xy; apply sum_lt_sum
    · intro i _; apply mul_le_mul_of_nonneg_left _ (hp _).le; apply prod_le_prod₀
      · intro j _; nlinarith only [mul_le_mul_of_nonneg_right hy.2 (hp j).le,small j]
      · intro j _; linarith only [mul_le_mul_of_nonneg_right xy.le (hp j).le]
    · refine ⟨1,mem_range.mpr (by omega),?_⟩; apply mul_lt_mul_of_pos_left _ (hp _)
      simp only [pref,prod_range_one]; linarith only [mul_lt_mul_of_pos_right xy (hp 0)]
  have interior p (ok : ∀ i,p i∈Ioo (0:ℝ) 1) : keep p∈Ioo (0:ℝ) 1 := by
    have a i := sub_pos.mpr (ok i).2; have b i : 1-p i<1 := by linarith only [(ok i).1]
    dsimp only [keep]; constructor
    · apply sub_pos.mpr; simpa using prod_lt_prod_of_nonempty₀ (s := univ) (g := fun _ => (1:ℝ))
        (fun i _ => a i) (fun i _ => b i) univ_nonempty
    · linarith only [prod_pos (s := univ) (fun i _ => a i)]
  have iffRoot z (hz : z∈Ioo (0:ℝ) 1) : root z ↔ G z=1 := by
    dsimp only [root]; rw [factor]; constructor
    · rintro ⟨_,eq⟩; exact mul_left_cancel₀ hz.1.ne' (eq.trans (mul_one _).symm)
    · intro eq; exact ⟨hz,by rw [eq,mul_one]⟩
  have existsRoot (h : 1<∑ i,m i) : ∃! z,root z := by
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) continuous.continuousOn
      (show 1∈Icc (G 1) (G 0) from ⟨low.le,by rw [ends]; exact h.le⟩)
    have iz : z∈Ioo (0:ℝ) 1 := ⟨hz.1.lt_of_ne (by rintro rfl; rw [ends] at eq; linarith),
      hz.2.lt_of_ne (by rintro rfl; linarith)⟩
    refine ⟨z,(iffRoot z iz).mpr eq,fun t ht => mono.injOn ⟨ht.1.1.le,ht.1.2.le⟩ hz
      (((iffRoot t ht.1).mp ht).trans eq.symm)⟩
  have toRoot p (ok : fit p) : root (keep p) ∧ p=fun i => keep p*m i := by
    have h := interior p ok.1
    have id : p=fun i => keep p*m i := funext fun i =>
      ((div_eq_iff h.1.ne').mp (ok.2 i)).trans (mul_comm ..)
    refine ⟨⟨h,?_⟩,id⟩; exact congrArg keep id.symm
  have toFit z (hz : root z) : fit (fun i => z*m i) := by
    refine ⟨fun i => ⟨mul_pos hz.1.1 (hm i).1,?_⟩,fun i => ?_⟩
    · exact (mul_lt_of_lt_one_left (hm i).1 hz.1.2).trans (hm i).2
    · rw [hz.2]; field_simp [hz.1.1.ne']
  refine ⟨⟨?_,fun h => let ⟨z,hz,_⟩ := existsRoot h; ⟨_,toFit z hz⟩⟩,existsRoot,?_⟩
  · rintro ⟨p,h⟩; obtain ⟨r,_⟩ := toRoot p h; rw [←ends,←(iffRoot (keep p) r.1).mp r]
    exact mono (by norm_num) ⟨r.1.1.le,r.1.2.le⟩ r.1.1
  · intro z hz; refine ⟨toFit z hz,fun p h => ?_⟩; obtain ⟨r,eq⟩ := toRoot p h
    have uniq := mono.injOn (show keep p∈Icc (0:ℝ) 1 from ⟨r.1.1.le,r.1.2.le⟩)
      ⟨hz.1.1.le,hz.1.2.le⟩ (((iffRoot _ r.1).mp r).trans ((iffRoot _ hz.1).mp hz).symm)
    simpa only [uniq] using eq

end MathlibExt.Probability
