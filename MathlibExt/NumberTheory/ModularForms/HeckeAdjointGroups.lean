/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Congruence subgroups for the Petersson adjointness of `T_p` on `Γ₀(N)`

For `M : ℕ`, the group `±Γ(M)` of the `γ ∈ SL(2, ℤ)` with `γ` or `-γ` in the principal congruence
subgroup `Γ(M)` is Mathlib's `Subgroup.adjoinNegOne` applied to `Γ(M)`; this file adds that
`𝒢.adjoinNegOne` is normal when `𝒢` is, and of finite index when `𝒢` is, so `±Γ(M)` is normal,
and of finite index for `M ≠ 0`. For `g ∈ GL(2, ℚ)` whose matrix is an integral matrix `A`,
with image `α` in `GL(2, ℝ)`, Mathlib's `CongruenceSubgroup.conjGL G α⁻¹` is the part of
`α G α⁻¹` in `SL(2, ℤ)`: `CongruenceSubgroup.mem_conjGL_inv_iff` says that `δ ∈ SL(2, ℤ)` lies in
it exactly when `A γ = δ A` for some `γ ∈ G`.

For a prime `p` not dividing `N` and an upper triangular integral `A` of determinant `p`, such as
the representatives `diag(p, 1)` and `!![1, j; 0, p]` of the right cosets of `Γ₀(N)` in
`Γ₀(N) diag(1, p) Γ₀(N)`:

* `CongruenceSubgroup.exists_Gamma0_mul_eq`, `CongruenceSubgroup.conjGL_inv_le_Gamma0`: the
  conjugate of `Γ₀(N) ⊓ ±Γ(p)` by `A` lies in `Γ₀(N)`;
* `CongruenceSubgroup.le_conjGL_inv`: it contains `Γ₀(N) ⊓ ±Γ(p²)`.

For every `p ≠ 0` and every integral `A` of determinant `p`, in particular for a prime `p`
dividing `N`, the principal congruence subgroups give the same containments:

* `CongruenceSubgroup.exists_mul_eq_of_mem_adjoinNegOne_Gamma_mul`,
  `CongruenceSubgroup.conjGL_inv_adjoinNegOne_Gamma_le`: the conjugate of `±Γ(p M)` by `A` lies
  in `±Γ(M)`;
* `CongruenceSubgroup.le_conjGL_inv_adjoinNegOne_Gamma`: it contains `±Γ(p² M)`;
* `CongruenceSubgroup.adjoinNegOne_Gamma_mul_le` and
  `CongruenceSubgroup.adjoinNegOne_Gamma_le_Gamma0`: `±Γ(a M) ≤ ±Γ(M)`, and `±Γ(M) ≤ Γ₀(N)` for
  `N ∣ M`.

These are the group-theoretic inputs to a proof of the self-adjointness of the Hecke operators
`T_p`, `p ∤ N`, for the Petersson product on cusp forms for `Γ₀(N)`: the integral over a
fundamental set of `Γ₀(N)` is computed on the smaller groups and transported by `A`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups

namespace Subgroup

variable {G : Type*} [Group G] [HasDistribNeg G]

-- `𝒢.adjoinNegOne` is normal when `𝒢` is, as `-1` is central.
instance instNormalAdjoinNegOne (𝒢 : Subgroup G) [h𝒢 : 𝒢.Normal] : 𝒢.adjoinNegOne.Normal where
  conj_mem n hn g := by
    rcases hn with hn | hn
    · exact Or.inl (h𝒢.conj_mem n hn g)
    · exact Or.inr (by simpa [mul_neg, neg_mul] using h𝒢.conj_mem _ hn g)

-- `𝒢.adjoinNegOne` has finite index when `𝒢` has, as it contains `𝒢`.
instance instFiniteIndexAdjoinNegOne (𝒢 : Subgroup G) [𝒢.FiniteIndex] :
    𝒢.adjoinNegOne.FiniteIndex :=
  Subgroup.finiteIndex_of_le 𝒢.le_adjoinNegOne

end Subgroup

namespace CongruenceSubgroup

-- `Γ(M)` is normal in `SL(2, ℤ)` (Mathlib's theorem `CongruenceSubgroup.Gamma_normal`, made an
-- instance here), so `±Γ(M)` is.
attribute [instance] CongruenceSubgroup.Gamma_normal

-- For `g ∈ GL(2, ℚ)` whose matrix is the integral matrix `A`, `δ ∈ SL(2, ℤ)` lies in
-- `conjGL G α⁻¹`, `α` the image of `g` in `GL(2, ℝ)`, exactly when `A γ = δ A` for some `γ ∈ G`.
theorem mem_conjGL_inv_iff {A : Matrix (Fin 2) (Fin 2) ℤ} {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ)) {G : Subgroup SL(2, ℤ)}
    {δ : SL(2, ℤ)} :
    δ ∈ conjGL G (GeneralLinearGroup.map (Rat.castHom ℝ) g)⁻¹ ↔
      ∃ γ ∈ G, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  have hα : ((GeneralLinearGroup.map (Rat.castHom ℝ) g : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = A.map (Int.castRingHom ℝ) := by
    ext i k
    rw [GeneralLinearGroup.map_apply, hg]
    simp
  rw [mem_conjGL]
  refine exists_congr fun γ => and_congr_right fun _ => ?_
  rw [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq, Units.ext_iff, Units.val_mul, Units.val_mul, hα]
  change A.map (Int.castRingHom ℝ) * (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ) ↔ _
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  exact (Matrix.map_injective (f := ⇑(Int.castRingHom ℝ)) Int.cast_injective).eq_iff

-- `-1 ∈ conjGL G g` when `-1 ∈ G`, as `-1` is central in `GL(2, ℝ)`.
theorem neg_one_mem_conjGL {G : Subgroup SL(2, ℤ)} (h : (-1 : SL(2, ℤ)) ∈ G)
    (g : GL (Fin 2) ℝ) : (-1 : SL(2, ℤ)) ∈ conjGL G g := by
  rw [mem_conjGL]
  refine ⟨-1, h, ?_⟩
  have h1 : SpecialLinearGroup.toGL (-1 : SL(2, ℝ)) = -1 := Units.ext (by simp)
  simp [h1]

variable {N p : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ}

-- An element of `Γ(M)` is `1 + M X` with `X` integral.
theorem exists_eq_one_add_smul {M : ℕ} {γ : SL(2, ℤ)} (h : γ ∈ Gamma M) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ, (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 + (M : ℤ) • X := by
  rw [Gamma_mem] at h
  obtain ⟨h00, h01, h10, h11⟩ := h
  obtain ⟨x00, e00⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 - 1)
    M).1 (by push_cast; rw [h00, sub_self])
  obtain ⟨x01, e01⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 h01
  obtain ⟨x10, e10⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 h10
  obtain ⟨x11, e11⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - 1)
    M).1 (by push_cast; rw [h11, sub_self])
  refine ⟨!![x00, x01; x10, x11], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

-- An element `1 + M X` of `SL(2, ℤ)`, `X` integral, lies in `Γ(M)`.
theorem mem_Gamma_of_eq {M : ℕ} {γ : SL(2, ℤ)} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 + (M : ℤ) • X) : γ ∈ Gamma M := by
  rw [Gamma_mem, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  simp

-- The lower left entry of the identity matrix.
private theorem one_one_zero : (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  simp

-- `-γ ∈ Γ₀(N)` for `γ ∈ Γ₀(N)`.
theorem neg_mem_Gamma0 {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 N) : -γ ∈ Gamma0 N := by
  rw [Gamma0_mem] at h ⊢
  simp [h]

-- `N ∣ x` from `N ∣ p ^ n * x`, for a prime `p` not dividing `N`.
private theorem dvd_of_dvd_pow_mul (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) {x : ℤ}
    (h : (N : ℤ) ∣ (p : ℤ) ^ n * x) : (N : ℤ) ∣ x := by
  have hcop : IsCoprime (N : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN).symm
  exact (hcop.pow_right (n := n)).dvd_of_dvd_mul_left h

-- (C1) for `γ ∈ Γ₀(N) ⊓ Γ(p)`, an upper triangular integral `A` of determinant `p` and a prime `p`
-- not dividing `N`: `δ = 1 + A X adj(A)` for `γ = 1 + p X`.
private theorem exists_Gamma0_mul_eq_of_mem_Gamma (hA : A 1 0 = 0) (hdet : A.det = p)
    (hp : p.Prime) (hpN : ¬ p ∣ N) {γ : SL(2, ℤ)} (h0 : γ ∈ Gamma0 N) (h : γ ∈ Gamma p) :
    ∃ δ ∈ Gamma0 N, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set D : Matrix (Fin 2) (Fin 2) ℤ := 1 + A * X * A.adjugate with hD
  have hDA : D * A = A * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [hX, hD, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (A * X), Matrix.adjugate_mul,
      hdet, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hDdet : D.det = 1 := by
    have e := congrArg Matrix.det hDA
    rw [Matrix.det_mul, Matrix.det_mul, hdet, γ.2, mul_one] at e
    exact mul_right_cancel₀ hp0 (e.trans (one_mul _).symm)
  refine ⟨(⟨D, hDdet⟩ : SL(2, ℤ)), ?_, hDA.symm⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  change ((D 1 0 : ℤ) : ZMod N) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hX10 : (N : ℤ) ∣ X 1 0 := by
    refine dvd_of_dvd_pow_mul hp hpN 1 ?_
    have e := congrFun (congrFun hX 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_one_zero,
      zero_add] at e
    rw [pow_one, ← e]
    exact h0
  rw [hD, Matrix.adjugate_fin_two]
  simp only [Matrix.add_apply, one_one_zero, zero_add, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, hA]
  ring_nf
  exact Dvd.dvd.mul_left hX10 _

-- (C1) For a prime `p` not dividing `N`, an upper triangular integral `A` of determinant `p` and
-- `γ ∈ Γ₀(N) ⊓ ±Γ(p)`, there is `δ ∈ Γ₀(N)` with `A γ = δ A`.
theorem exists_Gamma0_mul_eq (hA : A 1 0 = 0) (hdet : A.det = p) (hp : p.Prime) (hpN : ¬ p ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N ⊓ (Gamma p).adjoinNegOne) :
    ∃ δ ∈ Gamma0 N, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨h0, h | h⟩ := hγ
  · exact exists_Gamma0_mul_eq_of_mem_Gamma hA hdet hp hpN h0 h
  · obtain ⟨δ, hδ, e⟩ := exists_Gamma0_mul_eq_of_mem_Gamma hA hdet hp hpN (neg_mem_Gamma0 h0) h
    refine ⟨-δ, neg_mem_Gamma0 hδ, ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [← e, neg_neg]

-- The conjugate of `Γ₀(N) ⊓ ±Γ(p)` by an upper triangular integral `A` of determinant `p`, for a
-- prime `p` not dividing `N`, lies in `Γ₀(N)`; here `g ∈ GL(2, ℚ)` has matrix `A`.
theorem conjGL_inv_le_Gamma0 {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ)) (hA : A 1 0 = 0)
    (hdet : A.det = p) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    conjGL (Gamma0 N ⊓ (Gamma p).adjoinNegOne) (GeneralLinearGroup.map (Rat.castHom ℝ) g)⁻¹ ≤
      Gamma0 N := by
  intro δ hδ
  obtain ⟨γ, hγ, e⟩ := (mem_conjGL_inv_iff hg).1 hδ
  obtain ⟨δ', hδ', e'⟩ := exists_Gamma0_mul_eq hA hdet hp hpN hγ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  suffices h : δ = δ' from h ▸ hδ'
  apply Subtype.ext
  have e2 : (δ : Matrix (Fin 2) (Fin 2) ℤ) * A * A.adjugate =
      (δ' : Matrix (Fin 2) (Fin 2) ℤ) * A * A.adjugate := by
    rw [← e, e']
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at e2
  exact smul_right_injective _ hp0 e2

-- (C2) for `δ ∈ Γ₀(N) ⊓ Γ(p²)`, an upper triangular integral `A` of determinant `p` and a prime
-- `p` not dividing `N`: `γ = 1 + p adj(A) Y A` for `δ = 1 + p² Y`.
private theorem exists_mul_eq_of_mem_Gamma (hA : A 1 0 = 0) (hdet : A.det = p) (hp : p.Prime)
    (hpN : ¬ p ∣ N) {δ : SL(2, ℤ)} (h0 : δ ∈ Gamma0 N) (h : δ ∈ Gamma (p ^ 2)) :
    ∃ γ ∈ Gamma0 N ⊓ Gamma p,
      A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨Y, hY⟩ := exists_eq_one_add_smul h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set G : Matrix (Fin 2) (Fin 2) ℤ := 1 + (p : ℤ) • (A.adjugate * Y * A) with hG
  have hAG : A * G = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
    rw [hY, hG, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    push_cast
    rw [Matrix.smul_mul, sq]
  have hGdet : G.det = 1 := by
    have e := congrArg Matrix.det hAG
    rw [Matrix.det_mul, Matrix.det_mul, hdet, δ.2, one_mul] at e
    exact mul_left_cancel₀ hp0 (e.trans (mul_one _).symm)
  refine ⟨(⟨G, hGdet⟩ : SL(2, ℤ)), ⟨?_, mem_Gamma_of_eq (X := A.adjugate * Y * A) hG⟩, hAG⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  change ((G 1 0 : ℤ) : ZMod N) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hY10 : (N : ℤ) ∣ Y 1 0 := by
    refine dvd_of_dvd_pow_mul hp hpN 2 ?_
    have e := congrFun (congrFun hY 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_one_zero,
      zero_add] at e
    push_cast at e
    rw [← e]
    exact h0
  rw [hG, Matrix.adjugate_fin_two]
  simp only [Matrix.add_apply, one_one_zero, zero_add, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, hA]
  ring_nf
  exact Dvd.dvd.mul_left hY10 _

-- (C2) For a prime `p` not dividing `N` and an upper triangular integral `A` of determinant `p`,
-- the conjugate of `Γ₀(N) ⊓ ±Γ(p)` by `A` contains `Γ₀(N) ⊓ ±Γ(p²)`; here `g ∈ GL(2, ℚ)` has
-- matrix `A`.
theorem le_conjGL_inv {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ)) (hA : A 1 0 = 0)
    (hdet : A.det = p) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    Gamma0 N ⊓ (Gamma (p ^ 2)).adjoinNegOne ≤
      conjGL (Gamma0 N ⊓ (Gamma p).adjoinNegOne)
        (GeneralLinearGroup.map (Rat.castHom ℝ) g)⁻¹ := by
  rintro δ ⟨h0, h | h⟩
  · obtain ⟨γ, ⟨hγ0, hγ⟩, e⟩ := exists_mul_eq_of_mem_Gamma hA hdet hp hpN h0 h
    exact (mem_conjGL_inv_iff hg).2 ⟨γ, ⟨hγ0, Or.inl hγ⟩, e⟩
  · obtain ⟨γ, ⟨hγ0, hγ⟩, e⟩ := exists_mul_eq_of_mem_Gamma hA hdet hp hpN (neg_mem_Gamma0 h0) h
    refine (mem_conjGL_inv_iff hg).2 ⟨-γ, ⟨neg_mem_Gamma0 hγ0, Or.inr (by simpa using hγ)⟩, ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [e, neg_neg]

-- The next lemmas are the analogues, for every `p ≠ 0` with `det A = p` (in particular for a prime
-- `p` dividing `N`), of `exists_Gamma0_mul_eq`, `conjGL_inv_le_Gamma0` and `le_conjGL_inv`, which
-- need `p ∤ N`. They use the principal congruence subgroups `±Γ(p M)` and `±Γ(p² M)` instead of
-- `Γ₀(N) ⊓ ±Γ(p)` and `Γ₀(N) ⊓ ±Γ(p²)`.

-- `±Γ(a M) ≤ ±Γ(M)`.
theorem adjoinNegOne_Gamma_mul_le {a M : ℕ} :
    (Gamma (a * M)).adjoinNegOne ≤ (Gamma M).adjoinNegOne := by
  have key : ∀ γ : SL(2, ℤ), γ ∈ Gamma (a * M) → γ ∈ Gamma M := fun γ hγ => by
    obtain ⟨X, hX⟩ := exists_eq_one_add_smul hγ
    exact mem_Gamma_of_eq (X := (a : ℤ) • X) (by rw [hX, smul_smul, Nat.cast_mul, mul_comm])
  exact Subgroup.adjoinNegOne_mono key

-- `±Γ(M) ≤ Γ₀(N)` for `N ∣ M`.
theorem adjoinNegOne_Gamma_le_Gamma0 {M : ℕ} (hNM : N ∣ M) :
    (Gamma M).adjoinNegOne ≤ Gamma0 N := by
  have key : ∀ γ : SL(2, ℤ), γ ∈ Gamma M → γ ∈ Gamma0 N := fun γ hγ => by
    obtain ⟨X, hX⟩ := exists_eq_one_add_smul hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hX]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.one_apply_ne (by decide), zero_add]
    exact (Int.natCast_dvd_natCast.2 hNM).mul_right _
  rintro γ (hγ | hγ)
  · exact key γ hγ
  · simpa using neg_mem_Gamma0 (key _ hγ)

-- `A γ = δ A` with `δ = 1 + M A X adj(A) ∈ Γ(M)`, for `γ = 1 + p M X` and an integral `A` of
-- determinant `p ≠ 0`.
private theorem exists_mul_eq_of_mem_Gamma_mul {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {γ : SL(2, ℤ)} (h : γ ∈ Gamma (p * M)) :
    ∃ δ ∈ Gamma M, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul h
  have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  set D : Matrix (Fin 2) (Fin 2) ℤ := 1 + (M : ℤ) • (A * X * A.adjugate) with hD
  have hDA : D * A = A * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [hX, hD]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, Matrix.adjugate_mul, hdet, smul_smul]
    rw [Nat.cast_mul, mul_comm]
  have hDdet : D.det = 1 := by
    have e := congrArg Matrix.det hDA
    rw [Matrix.det_mul, Matrix.det_mul, hdet, γ.2, mul_one] at e
    exact mul_right_cancel₀ hp0' (e.trans (one_mul _).symm)
  exact ⟨⟨D, hDdet⟩, mem_Gamma_of_eq hD, hDA.symm⟩

-- For an integral `A` of determinant `p ≠ 0` and `γ ∈ ±Γ(p M)`, there is `δ ∈ ±Γ(M)` with
-- `A γ = δ A`.
theorem exists_mul_eq_of_mem_adjoinNegOne_Gamma_mul {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {γ : SL(2, ℤ)} (h : γ ∈ (Gamma (p * M)).adjoinNegOne) :
    ∃ δ ∈ (Gamma M).adjoinNegOne,
      A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  rcases h with h | h
  · obtain ⟨δ, hδ, e⟩ := exists_mul_eq_of_mem_Gamma_mul hp0 hdet h
    exact ⟨δ, Or.inl hδ, e⟩
  · obtain ⟨δ, hδ, e⟩ := exists_mul_eq_of_mem_Gamma_mul hp0 hdet h
    refine ⟨-δ, Or.inr (by rwa [neg_neg]), ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [← e, neg_neg]

-- The conjugate of `±Γ(p M)` by an integral `A` of determinant `p ≠ 0` lies in `±Γ(M)`; here
-- `g ∈ GL(2, ℚ)` has matrix `A`.
theorem conjGL_inv_adjoinNegOne_Gamma_le {M : ℕ} {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ)) (hp0 : p ≠ 0)
    (hdet : A.det = p) :
    conjGL (Gamma (p * M)).adjoinNegOne (GeneralLinearGroup.map (Rat.castHom ℝ) g)⁻¹ ≤
      (Gamma M).adjoinNegOne := by
  intro δ hδ
  obtain ⟨γ, hγ, e⟩ := (mem_conjGL_inv_iff hg).1 hδ
  obtain ⟨δ', hδ', e'⟩ := exists_mul_eq_of_mem_adjoinNegOne_Gamma_mul hp0 hdet hγ
  have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  suffices h : δ = δ' from h ▸ hδ'
  apply Subtype.ext
  have e2 : (δ : Matrix (Fin 2) (Fin 2) ℤ) * A * A.adjugate =
      (δ' : Matrix (Fin 2) (Fin 2) ℤ) * A * A.adjugate := by
    rw [← e, e']
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at e2
  exact smul_right_injective _ hp0' e2

-- `A γ = δ A` with `γ = 1 + p M adj(A) Y A ∈ Γ(p M)`, for `δ = 1 + p² M Y` and an integral `A`
-- of determinant `p ≠ 0`.
private theorem exists_mul_eq_of_mem_Gamma_mul_mul {M : ℕ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {δ : SL(2, ℤ)} (h : δ ∈ Gamma (p * (p * M))) :
    ∃ γ ∈ Gamma (p * M),
      A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨Y, hY⟩ := exists_eq_one_add_smul h
  have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  set G : Matrix (Fin 2) (Fin 2) ℤ := 1 + ((p * M : ℕ) : ℤ) • (A.adjugate * Y * A) with hG
  have hAG : A * G = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
    rw [hY, hG, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate, hdet,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 2
    push_cast
    ring
  have hGdet : G.det = 1 := by
    have e := congrArg Matrix.det hAG
    rw [Matrix.det_mul, Matrix.det_mul, hdet, δ.2, one_mul] at e
    exact mul_left_cancel₀ hp0' (e.trans (mul_one _).symm)
  exact ⟨⟨G, hGdet⟩, mem_Gamma_of_eq hG, hAG⟩

-- The conjugate of `±Γ(p M)` by an integral `A` of determinant `p ≠ 0` contains `±Γ(p² M)`; here
-- `g ∈ GL(2, ℚ)` has matrix `A`.
theorem le_conjGL_inv_adjoinNegOne_Gamma {M : ℕ} {g : GL (Fin 2) ℚ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ)) (hp0 : p ≠ 0)
    (hdet : A.det = p) :
    (Gamma (p * (p * M))).adjoinNegOne ≤
      conjGL (Gamma (p * M)).adjoinNegOne (GeneralLinearGroup.map (Rat.castHom ℝ) g)⁻¹ := by
  rintro δ (h | h)
  · obtain ⟨γ, hγ, e⟩ := exists_mul_eq_of_mem_Gamma_mul_mul hp0 hdet h
    exact (mem_conjGL_inv_iff hg).2 ⟨γ, Or.inl hγ, e⟩
  · obtain ⟨γ, hγ, e⟩ := exists_mul_eq_of_mem_Gamma_mul_mul hp0 hdet h
    refine (mem_conjGL_inv_iff hg).2 ⟨-γ, Or.inr (by rwa [neg_neg]), ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [e, neg_neg]

end CongruenceSubgroup
