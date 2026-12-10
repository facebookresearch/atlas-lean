/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0
public import MathlibExt.NumberTheory.ModularForms.GammaH

/-!
# Right cosets of `Γ₁(N)` in the matrices of determinant `p` congruent to `(1 *; 0 p)`

For a prime `p` not dividing `N`, let `Δ_p` (`CongruenceSubgroup.heckeSetGamma1 N p`) be the set of
integral matrices `β` with `det β = p` and `β ≡ (1 *; 0 p) (mod N)`. Following Stein's Lemma 8.6:

* `CongruenceSubgroup.mul_mem_heckeSetGamma1`, `CongruenceSubgroup.mem_heckeSetGamma1_mul`:
  `Γ₁(N) Δ_p ⊆ Δ_p` and `Δ_p Γ₁(N) ⊆ Δ_p`;
* `CongruenceSubgroup.exists_mem_Gamma1_mul_eq`: every `β ∈ Δ_p` is `γ r` with `γ ∈ Γ₁(N)` and `r`
  one of the `p + 1` matrices of `CongruenceSubgroup.heckeRepsGamma1 p σ`, namely
  `(1 j; 0 p)`, `0 ≤ j < p`, and `σ (p 0; 0 1)`, for any `σ ∈ Γ₀(N)` with lower right entry
  congruent to `p`;
* `CongruenceSubgroup.heckeRepsGamma1_eq_of_mul_eq`: two of these with `γ r = γ' r'`,
  `γ, γ' ∈ SL₂(ℤ)`, are equal, so the right cosets `Γ₁(N) r` are distinct;
* `CongruenceSubgroup.heckeSetGamma1_eq_iUnion`: Stein's Lemma 8.6 for `n = p`, bundling these.

## References

* W. A. Stein, *Explicitly Computing Modular Forms*, §8.3.1, Lemma 8.6 and its proof,
  pp. 126–128.
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

namespace CongruenceSubgroup

variable {N p : ℕ}

/-- **The matrices of determinant `p` congruent to `(1 *; 0 p)`.** The set `Δ_p` of integral
matrices `β` with `det β = p` and `β ≡ (1 *; 0 p) (mod N)`: the upper left entry is congruent to
`1`, the lower left to `0` and the lower right to `p` modulo `N`. -/
def heckeSetGamma1 (N p : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {β | β.det = p ∧ ((β 0 0 : ℤ) : ZMod N) = 1 ∧ ((β 1 0 : ℤ) : ZMod N) = 0 ∧
    ((β 1 1 : ℤ) : ZMod N) = p}

theorem mem_heckeSetGamma1 {β : Matrix (Fin 2) (Fin 2) ℤ} :
    β ∈ heckeSetGamma1 N p ↔ β.det = p ∧ ((β 0 0 : ℤ) : ZMod N) = 1 ∧
      ((β 1 0 : ℤ) : ZMod N) = 0 ∧ ((β 1 1 : ℤ) : ZMod N) = p :=
  Iff.rfl

/-- `Γ₁(N) Δ_p ⊆ Δ_p`: for `γ ∈ Γ₁(N)` and `β ∈ Δ_p`, `γ β ∈ Δ_p`. -/
theorem mul_mem_heckeSetGamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N)
    {β : Matrix (Fin 2) (Fin 2) ℤ} (hβ : β ∈ heckeSetGamma1 N p) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * β ∈ heckeSetGamma1 N p := by
  obtain ⟨hdet, h00, h10, h11⟩ := hβ
  obtain ⟨g00, g11, g10⟩ := (Gamma1_mem N γ).1 hγ
  refine ⟨by rw [Matrix.det_mul, γ.det_coe, one_mul, hdet], ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;>
    simp only [h00, h10, h11, g00, g11, g10] <;> ring

/-- `Δ_p Γ₁(N) ⊆ Δ_p`: for `β ∈ Δ_p` and `γ ∈ Γ₁(N)`, `β γ ∈ Δ_p`. -/
theorem mem_heckeSetGamma1_mul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N)
    {β : Matrix (Fin 2) (Fin 2) ℤ} (hβ : β ∈ heckeSetGamma1 N p) :
    β * (γ : Matrix (Fin 2) (Fin 2) ℤ) ∈ heckeSetGamma1 N p := by
  obtain ⟨hdet, h00, h10, h11⟩ := hβ
  obtain ⟨g00, g11, g10⟩ := (Gamma1_mem N γ).1 hγ
  refine ⟨by rw [Matrix.det_mul, γ.det_coe, mul_one, hdet], ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;>
    simp only [h00, h10, h11, g00, g11, g10] <;> ring

/-- **Representatives of the right cosets of `Γ₁(N)` in `Δ_p`.** For `σ ∈ SL₂(ℤ)`, the matrices
`(1 j; 0 p)`, `0 ≤ j < p`, and `σ (p 0; 0 1)`. For a prime `p` not dividing `N` and `σ ∈ Γ₀(N)`
with lower right entry congruent to `p`, they represent the right cosets of `Γ₁(N)` in `Δ_p`
(`exists_mem_Gamma1_mul_eq`, `heckeRepsGamma1_eq_of_mul_eq`). -/
noncomputable def heckeRepsGamma1 (p : ℕ) (σ : SL(2, ℤ)) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  insert ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1])
    ((Finset.range p).image fun j : ℕ => !![1, (j : ℤ); 0, (p : ℤ)])

/-- The representatives lie in `Δ_p`, for `σ ∈ Γ₀(N)` with lower right entry congruent to `p`. -/
theorem heckeRepsGamma1_subset {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 N)
    (hσp : ((σ 1 1 : ℤ) : ZMod N) = p) {r : Matrix (Fin 2) (Fin 2) ℤ}
    (hr : r ∈ heckeRepsGamma1 p σ) : r ∈ heckeSetGamma1 N p := by
  rw [heckeRepsGamma1, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr with rfl | ⟨j, -, rfl⟩
  · have hσ0 : (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.1 hσ
    have hda := gamma0_d_mul_a N ⟨σ, hσ⟩
    change (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) *
      (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) = 1 at hda
    refine ⟨by rw [Matrix.det_mul, σ.det_coe, one_mul, Matrix.det_fin_two_of]; ring, ?_, ?_, ?_⟩ <;>
      simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
        mul_zero, mul_one, add_zero, zero_add, Int.cast_mul, Int.cast_natCast, hσ0, zero_mul]
    · rw [hσp] at hda; rw [mul_comm]; exact hda
    · exact hσp
  · refine ⟨by rw [Matrix.det_fin_two_of]; ring, ?_, ?_, ?_⟩ <;> simp

/- Each representative is `τ r₀` with `τ ∈ SL₂(ℤ)` and `r₀` one of main's representatives for
`SL₂(ℤ)`: take `τ = σ` for the diagonal one and `τ = 1` otherwise. -/
private theorem exists_eq_mul_of_mem_heckeRepsGamma1 (hp : p.Prime) {σ : SL(2, ℤ)}
    {r : Matrix (Fin 2) (Fin 2) ℤ} (hr : r ∈ heckeRepsGamma1 p σ) :
    ∃ τ : SL(2, ℤ), ∃ r₀ ∈ WLight.modularPolynomialReps p,
      r = (τ : Matrix (Fin 2) (Fin 2) ℤ) * r₀ ∧
        (r₀ = !![(p : ℤ), 0; 0, 1] → r = (σ : Matrix (Fin 2) (Fin 2) ℤ) * r₀) ∧
        (r₀ ≠ !![(p : ℤ), 0; 0, 1] → r = r₀) := by
  rw [WLight.modularPolynomialReps_prime hp] at *
  rw [heckeRepsGamma1, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr with rfl | ⟨j, hj, rfl⟩
  · exact ⟨σ, _, Finset.mem_insert_self _ _, rfl, fun _ => rfl, fun h => absurd rfl h⟩
  · refine ⟨1, _, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩), by simp,
      fun h => ?_, fun _ => rfl⟩
    have := congrFun (congrFun h 0) 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one] at this
    exact absurd this (by exact_mod_cast (Nat.Prime.one_lt hp).ne)

/-- **The right cosets are distinct.** For a prime `p` and `σ ∈ SL₂(ℤ)`, if `γ r = γ' r'` with
`γ, γ' ∈ SL₂(ℤ)` and `r, r'` in `heckeRepsGamma1 p σ`, then `r = r'`: writing `r = τ r₀`,
`r' = τ' r₀'` with `τ, τ' ∈ SL₂(ℤ)`, uniqueness of the Hermite normal form
(`WLight.modularPolynomialReps_eq_of_mul_eq`) gives `r₀ = r₀'`, and then `r = r'`. -/
theorem heckeRepsGamma1_eq_of_mul_eq (hp : p.Prime) {σ : SL(2, ℤ)} {γ γ' : SL(2, ℤ)}
    {r r' : Matrix (Fin 2) (Fin 2) ℤ} (hr : r ∈ heckeRepsGamma1 p σ)
    (hr' : r' ∈ heckeRepsGamma1 p σ)
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) * r = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * r') : r = r' := by
  obtain ⟨τ, r₀, hr₀, rfl, hd, hu⟩ := exists_eq_mul_of_mem_heckeRepsGamma1 hp hr
  obtain ⟨τ', r₀', hr₀', rfl, hd', hu'⟩ := exists_eq_mul_of_mem_heckeRepsGamma1 hp hr'
  have h2 : (((γ' * τ')⁻¹ * (γ * τ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * r₀ = r₀' := by
    have hinv : (((γ' * τ')⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((γ' * τ' : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h' : ((γ * τ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * r₀ =
        ((γ' * τ' : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * r₀' := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, h]
    rw [Matrix.SpecialLinearGroup.coe_mul _ (γ * τ), Matrix.mul_assoc, h', ← Matrix.mul_assoc,
      hinv, Matrix.one_mul]
  obtain ⟨rfl, -⟩ := WLight.modularPolynomialReps_eq_of_mul_eq hr₀ hr₀' _ h2
  by_cases hdiag : r₀ = !![(p : ℤ), 0; 0, 1]
  · rw [hd hdiag, hd' hdiag]
  · rw [hu hdiag, hu' hdiag]

/-- **Every element of `Δ_p` is in a right coset of a representative.** For a prime `p` not
dividing `N` and `σ ∈ Γ₀(N)` with lower right entry congruent to `p`, every `β ∈ Δ_p` is `γ r` with
`γ ∈ Γ₁(N)` and `r ∈ heckeRepsGamma1 p σ`. By the decomposition for `Γ₀(N)`
(`exists_mem_Gamma0_mul_eq`), `β = γ₀ r₀` with `γ₀ ∈ Γ₀(N)` and `r₀` one of `(p 0; 0 1)`,
`(1 j; 0 p)`; comparing entries modulo `N`, `γ₀ ∈ Γ₁(N)` in the second case, and `γ₀ σ⁻¹ ∈ Γ₁(N)` in
the first, as `p` is invertible modulo `N`. -/
theorem exists_mem_Gamma1_mul_eq (hp : p.Prime) (hpN : ¬ p ∣ N) {σ : SL(2, ℤ)}
    (hσ : σ ∈ Gamma0 N) (hσp : ((σ 1 1 : ℤ) : ZMod N) = p) {β : Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : β ∈ heckeSetGamma1 N p) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma1 N ∧ ∃ r ∈ heckeRepsGamma1 p σ,
      β = (γ : Matrix (Fin 2) (Fin 2) ℤ) * r := by
  obtain ⟨hdet, h00, h10, h11⟩ := hβ
  have hc : (N : ℤ) ∣ β 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 h10
  obtain ⟨γ₀, hγ₀, r₀, hr₀, rfl⟩ := exists_mem_Gamma0_mul_eq hp hpN β hdet hc
  have hpu : IsUnit (p : ZMod N) := (ZMod.unitOfCoprime p
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)).isUnit
  have g10 : (((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.1 hγ₀
  rw [WLight.modularPolynomialReps_prime hp, Finset.mem_insert, Finset.mem_image] at hr₀
  rcases hr₀ with rfl | ⟨j, hj, rfl⟩
  · -- `r₀ = (p 0; 0 1)`: take `γ₀ σ⁻¹`
    have e00 : (((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) * p = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    have e11 : (((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) = p := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11
    have hσ0 : (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.1 hσ
    have hda := gamma0_d_mul_a N ⟨σ, hσ⟩
    change (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) *
      (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) = 1 at hda
    rw [hσp] at hda
    refine ⟨γ₀ * σ⁻¹, ?_, (σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1],
      Finset.mem_insert_self _ _, ?_⟩
    · rw [Gamma1_mem]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg]
      refine ⟨?_, ?_, ?_⟩
      · simp only [hσ0, hσp, mul_zero, neg_zero, add_zero]; rw [mul_comm] at e00; rw [mul_comm]
        exact e00
      · simp only [g10, e11, zero_mul, zero_add]
        exact hda
      · simp only [g10, hσ0, e11, zero_mul, mul_zero, neg_zero, add_zero]
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
        (((σ⁻¹ : SL(2, ℤ))) : Matrix (Fin 2) (Fin 2) ℤ), ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  · -- `r₀ = (1 j; 0 p)`: `γ₀ ∈ Γ₁(N)`
    have e00 : (((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    have e11 : (((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) * p = p := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, g10] using h11
    have e11' : (((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) = 1 :=
      hpu.mul_left_inj.1 (e11.trans (one_mul _).symm)
    exact ⟨γ₀, (Gamma1_mem N γ₀).2 ⟨e00, e11', g10⟩, _,
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩), rfl⟩

/-- For prime `p` and any `σ ∈ SL₂(ℤ)`, the `p + 1` representatives are distinct: the upper right
entry separates the matrices `(1 j; 0 p)`, and `σ (p 0; 0 1)` is none of them by uniqueness of the
Hermite normal form. -/
theorem card_heckeRepsGamma1 (hp : p.Prime) (σ : SL(2, ℤ)) :
    (heckeRepsGamma1 p σ).card = p + 1 := by
  rw [heckeRepsGamma1, Finset.card_insert_of_notMem, Finset.card_image_of_injective,
    Finset.card_range]
  · intro i j h
    have := congrFun (congrFun h 0) 1
    simpa using this
  · intro hmem
    obtain ⟨j, hj, hjr⟩ := Finset.mem_image.1 hmem
    have hd : !![(p : ℤ), 0; 0, 1] ∈ WLight.modularPolynomialReps p := by
      rw [WLight.modularPolynomialReps_prime hp]; exact Finset.mem_insert_self _ _
    have hu : !![1, (j : ℤ); 0, (p : ℤ)] ∈ WLight.modularPolynomialReps p := by
      rw [WLight.modularPolynomialReps_prime hp]
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩)
    obtain ⟨heq, -⟩ := WLight.modularPolynomialReps_eq_of_mul_eq hd hu σ hjr.symm
    have := congrFun (congrFun heq 0) 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one] at this
    exact absurd this (by exact_mod_cast (Nat.Prime.one_lt hp).ne')

/-- **Stein's Lemma 8.6 for `n = p`.** Let `p` be a prime not dividing `N` and `σ ∈ Γ₀(N)` with
lower right entry congruent to `p` modulo `N`; this generalizes Stein's
`σ_p ≡ (p⁻¹ 0; 0 p) (mod N)`, as for `σ ∈ Γ₀(N)` the diagonal entries are then `p⁻¹` and `p` and
the upper right entry is free. Then the set `Δ_p` of integral matrices of determinant `p`
congruent to `(1 *; 0 p)` modulo `N` satisfies `Γ₁(N) Δ_p ⊆ Δ_p` and `Δ_p Γ₁(N) ⊆ Δ_p`, and it is
the union of the right cosets `Γ₁(N) r` over the `p + 1` matrices `r` of `heckeRepsGamma1 p σ`,
namely `(1 j; 0 p)`, `0 ≤ j < p`, and `σ (p 0; 0 1)`; these cosets are pairwise disjoint, as
`γ r = γ' r'` with `γ, γ' ∈ SL₂(ℤ)` forces `r = r'`. -/
theorem heckeSetGamma1_eq_iUnion (hp : p.Prime) (hpN : ¬ p ∣ N) {σ : SL(2, ℤ)}
    (hσ : σ ∈ Gamma0 N) (hσp : ((σ 1 1 : ℤ) : ZMod N) = p) :
    (∀ γ : SL(2, ℤ), γ ∈ Gamma1 N → ∀ β ∈ heckeSetGamma1 N p,
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * β ∈ heckeSetGamma1 N p ∧
        β * (γ : Matrix (Fin 2) (Fin 2) ℤ) ∈ heckeSetGamma1 N p) ∧
    heckeSetGamma1 N p = ⋃ r ∈ heckeRepsGamma1 p σ,
      {β | ∃ γ : SL(2, ℤ), γ ∈ Gamma1 N ∧ β = (γ : Matrix (Fin 2) (Fin 2) ℤ) * r} ∧
    (∀ r ∈ heckeRepsGamma1 p σ, ∀ r' ∈ heckeRepsGamma1 p σ, ∀ γ γ' : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * r = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * r' → r = r') ∧
    (heckeRepsGamma1 p σ).card = p + 1 := by
  refine ⟨fun γ hγ β hβ => ⟨mul_mem_heckeSetGamma1 hγ hβ, mem_heckeSetGamma1_mul hγ hβ⟩, ?_,
    fun r hr r' hr' γ γ' h => heckeRepsGamma1_eq_of_mul_eq hp hr hr' h, card_heckeRepsGamma1 hp σ⟩
  ext β
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hβ
    obtain ⟨γ, hγ, r, hr, rfl⟩ := exists_mem_Gamma1_mul_eq hp hpN hσ hσp hβ
    exact ⟨r, hr, γ, hγ, rfl⟩
  · rintro ⟨r, hr, γ, hγ, rfl⟩
    exact mul_mem_heckeSetGamma1 hγ (heckeRepsGamma1_subset hσ hσp hr)

end CongruenceSubgroup
