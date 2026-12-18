/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.IdeleNorm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.Linarith

/-!
# The full idele class group of a number field is not compact

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Lemma 3.12, p. 102.
-/

namespace MetaMathlibExt
open NumberField NumberField.TopologicalIdeleGroup IsDedekindDomain Filter Topology
open scoped NumberField RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]
private abbrev P := HeightOneSpectrum (𝓞 K)
private lemma unit_norm {v : P K} (u : (v.adicCompletion K)ˣ)
    (hu : u ∈ localIntegralUnitSubgroup (𝓞 K) K v) : ‖(u : v.adicCompletion K)‖ = 1 := by
  obtain ⟨ha,hb⟩ := (mem_localIntegralUnitSubgroup ..).mp hu
  have H : ‖(↑u⁻¹ : v.adicCompletion K)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr hb
  have na : ‖(u : v.adicCompletion K)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ha
  have hmul : ‖(u : v.adicCompletion K)‖ * ‖(↑u⁻¹ : v.adicCompletion K)‖ = 1 := by
    rw [← norm_mul]; simp
  exact le_antisymm na (by nlinarith [mul_le_mul_of_nonneg_left H (norm_nonneg u.val)])

private lemma finite_cont : Continuous (fun a : FiniteIdeleGroup (𝓞 K) K ↦
    ∏ᶠ v : P K, ‖(a v : v.adicCompletion K)‖) := by
  classical
  let R := fun v : P K ↦ (v.adicCompletion K)ˣ
  let U := fun v : P K ↦ (localIntegralUnitSubgroup (𝓞 K) K v : Set (R v))
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  have hF : Sᶜ.Finite := mem_cofinite.mp (le_principal_iff.mp hS)
  let f := fun (x : Πʳ v, [R v, U v]_[𝓟 S]) (v : P K) ↦ ‖(x v : v.adicCompletion K)‖
  have eqn (x : Πʳ v, [R v, U v]_[𝓟 S]) : (∏ᶠ v, f x v) = ∏ v ∈ hF.toFinset, f x v := by
    apply finprod_eq_prod_of_mulSupport_subset; intro v hv; apply hF.mem_toFinset.mpr
    intro hmem; apply hv; apply unit_norm K _; exact x.2 hmem
  change Continuous (fun x ↦ ∏ᶠ v, f x v)
  simp_rw [eqn]
  apply continuous_finsetProd; intro v _
  exact (Units.continuous_val.comp (RestrictedProduct.continuous_eval v)).norm

private lemma all_cont : Continuous (adelicNorm K) := by
  let i (a : InfiniteIdeleGroup K) := ∏ w : InfinitePlace K, ‖(a w : w.Completion)‖ ^ w.mult
  have hi : Continuous i := by
    apply continuous_finsetProd; intro w _
    exact ((Units.continuous_val.comp (continuous_apply w)).norm.pow w.mult)
  exact (hi.comp continuous_fst).mul ((finite_cont K).comp continuous_snd)

/-- **The full idele class group of a number field is not compact.**
Let $K$ be a number field with ring of integers $\mathcal O_K$. Give its ideles the
restricted-product topology and divide by the diagonal image of $K^\times$. The resulting
topological group is not compact.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Lemma 3.12, p. 102, in the number-field case. -/
public theorem number_field_idele_class_group_noncompact :
    ¬ CompactSpace (TopologicalIdeleClassGroup (𝓞 K) K) := by
  classical
  intro H
  let N := principalIdeles (𝓞 K) K
  let q := QuotientGroup.mk' N
  let d := QuotientGroup.lift N (adelicNorm K) (principalIdeles_le_normOneIdeles K)
  have hd : Continuous d := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr (all_cont K)
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image hd.continuousOn
  let t (w : InfinitePlace K) : w.Completion := ↑(WithAbs.toAbs w.1 (2 : K))
  have ht (w : InfinitePlace K) : ‖t w‖ = 2 := by
    rw [show ‖t w‖ = w (2 : K) from AbsoluteValue.Completion.norm_coe _]
    simpa using w.map_natCast 2
  have ht0 (w : InfinitePlace K) : t w ≠ 0 := by
    intro he; have h := ht w; rw [he,norm_zero] at h; norm_num at h
  let a : TopologicalIdeleGroup (𝓞 K) K := (fun w ↦ Units.mk0 (t w) (ht0 w),1)
  have ha : adelicNorm K a = (2 : ℝ) ^ Module.finrank ℚ K := by
    rw [adelicNorm_apply]
    have hi (w : InfinitePlace K) : ‖(a.1 w : w.Completion)‖ = 2 := ht w
    have hf (v : P K) : ‖(a.2 v : v.adicCompletion K)‖ = 1 := by
      change ‖(1 : v.adicCompletion K)‖ = 1; simp
    simp_rw [hi,hf]; rw [finprod_one,mul_one,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  have ha' : 1 < adelicNorm K a := by
    rw [ha]; exact one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b ha'
  have hle := hb (Set.mem_image_of_mem d (Set.mem_univ (q (a^n))))
  change adelicNorm K (a^n) ≤ b at hle; rw [map_pow] at hle; exact hn.not_ge hle

end MetaMathlibExt
