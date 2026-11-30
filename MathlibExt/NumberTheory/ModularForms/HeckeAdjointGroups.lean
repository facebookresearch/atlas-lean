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

For `M : ℕ`, `CongruenceSubgroup.pmGamma M` is the group `±Γ(M)` of the `γ ∈ SL(2, ℤ)` with `γ` or
`-γ` in the principal congruence subgroup `Γ(M)`; it is normal, of finite index for `M ≠ 0`, and
contains `-1`. For an integral matrix `A`, `CongruenceSubgroup.conjByIntMatrix A G` is the group of
the `δ ∈ SL(2, ℤ)` with `A γ = δ A` for some `γ ∈ G`, the part of `A G A⁻¹` in `SL(2, ℤ)`.

For a prime `p` not dividing `N` and an upper triangular integral `A` of determinant `p`, such as
the representatives `diag(p, 1)` and `!![1, j; 0, p]` of the right cosets of `Γ₀(N)` in
`Γ₀(N) diag(1, p) Γ₀(N)`:

* `CongruenceSubgroup.exists_Gamma0_mul_eq`, `CongruenceSubgroup.conjByIntMatrix_le_Gamma0`: the
  conjugate of `Γ₀(N) ⊓ ±Γ(p)` by `A` lies in `Γ₀(N)`;
* `CongruenceSubgroup.le_conjByIntMatrix`: it contains `Γ₀(N) ⊓ ±Γ(p²)`.

These are the group-theoretic inputs to the self-adjointness of the Hecke operators `T_p`, `p ∤ N`,
for the Petersson product on cusp forms for `Γ₀(N)` (`CuspForm.petersson_heckeTLin`): the integral
over a fundamental set of `Γ₀(N)` is computed on the smaller groups and transported by `A`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups

namespace CongruenceSubgroup

-- `±Γ(M)`: the `γ ∈ SL(2, ℤ)` with `γ` or `-γ` in the principal congruence subgroup `Γ(M)`.
def pmGamma (M : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ | γ ∈ Gamma M ∨ -γ ∈ Gamma M}
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (mul_mem ha hb)
    · exact Or.inr (by simpa [mul_neg] using mul_mem ha hb)
    · exact Or.inr (by simpa [neg_mul] using mul_mem ha hb)
    · exact Or.inl (by simpa using mul_mem ha hb)
  one_mem' := Or.inl (one_mem _)
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (inv_mem ha)
    · have e : (-a)⁻¹ = -a⁻¹ := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
      exact Or.inr (by simpa [e] using inv_mem ha)

-- Membership in `±Γ(M)`.
theorem mem_pmGamma {M : ℕ} {γ : SL(2, ℤ)} : γ ∈ pmGamma M ↔ γ ∈ Gamma M ∨ -γ ∈ Gamma M :=
  Iff.rfl

-- `-1 ∈ ±Γ(M)`.
theorem neg_one_mem_pmGamma (M : ℕ) : (-1 : SL(2, ℤ)) ∈ pmGamma M :=
  Or.inr (by simp)

-- `±Γ(M)` is normal in `SL(2, ℤ)`, as `Γ(M)` is.
instance (M : ℕ) : (pmGamma M).Normal where
  conj_mem n hn g := by
    rcases hn with hn | hn
    · exact Or.inl ((Gamma_normal M).conj_mem n hn g)
    · exact Or.inr (by simpa [mul_neg, neg_mul] using (Gamma_normal M).conj_mem _ hn g)

-- `±Γ(M)` has finite index for `M ≠ 0`, as it contains `Γ(M)`.
instance (M : ℕ) [NeZero M] : (pmGamma M).FiniteIndex :=
  Subgroup.finiteIndex_of_le (H := Gamma M) fun _ h => Or.inl h

-- For an integral matrix `A` and `G ≤ SL(2, ℤ)`, the `δ ∈ SL(2, ℤ)` with `A γ = δ A` for some
-- `γ ∈ G`: the elements of `SL(2, ℤ)` in the conjugate `A G A⁻¹` when `det A ≠ 0`.
def conjByIntMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) (G : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℤ) where
  carrier := {δ | ∃ γ ∈ G, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A}
  mul_mem' := by
    rintro δ₁ δ₂ ⟨γ₁, h₁, e₁⟩ ⟨γ₂, h₂, e₂⟩
    refine ⟨γ₁ * γ₂, mul_mem h₁ h₂, ?_⟩
    simp only [SpecialLinearGroup.coe_mul]
    rw [← Matrix.mul_assoc, e₁, Matrix.mul_assoc, e₂, Matrix.mul_assoc]
  one_mem' := ⟨1, one_mem G, by simp⟩
  inv_mem' := by
    rintro δ ⟨γ, h, e⟩
    refine ⟨γ⁻¹, inv_mem h, ?_⟩
    have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel γ)
    have hδ : ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel δ)
    calc A * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
        = ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * δ * A *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [hδ, Matrix.one_mul]
      _ = ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (A * γ) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * A := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hγ, Matrix.mul_one]

-- Membership in `conjByIntMatrix A G`.
theorem mem_conjByIntMatrix {A : Matrix (Fin 2) (Fin 2) ℤ} {G : Subgroup SL(2, ℤ)} {δ : SL(2, ℤ)} :
    δ ∈ conjByIntMatrix A G ↔
      ∃ γ ∈ G, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A :=
  Iff.rfl

-- `-1 ∈ conjByIntMatrix A G` when `-1 ∈ G`.
theorem neg_one_mem_conjByIntMatrix {A : Matrix (Fin 2) (Fin 2) ℤ} {G : Subgroup SL(2, ℤ)}
    (h : (-1 : SL(2, ℤ)) ∈ G) : (-1 : SL(2, ℤ)) ∈ conjByIntMatrix A G :=
  ⟨-1, h, by simp⟩

variable {N p : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ}

-- An element of `Γ(M)` is `1 + M X` with `X` integral.
private theorem exists_eq_one_add_smul {M : ℕ} {γ : SL(2, ℤ)} (h : γ ∈ Gamma M) :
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
private theorem mem_Gamma_of_eq {M : ℕ} {γ : SL(2, ℤ)} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 + (M : ℤ) • X) : γ ∈ Gamma M := by
  rw [Gamma_mem, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  simp

-- The lower left entry of the identity matrix.
private theorem one_one_zero : (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  simp

-- `-γ ∈ Γ₀(N)` for `γ ∈ Γ₀(N)`.
private theorem neg_mem_Gamma0 {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 N) : -γ ∈ Gamma0 N := by
  rw [Gamma0_mem] at h ⊢
  simp [h]

-- `N ∣ x` from `N ∣ p ^ n * x`, for a prime `p` not dividing `N`.
private theorem dvd_of_dvd_pow_mul (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) {x : ℤ}
    (h : (N : ℤ) ∣ (p : ℤ) ^ n * x) : (N : ℤ) ∣ x := by
  have hcop : IsCoprime (N : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN).symm
  exact (hcop.pow_right (n := n)).dvd_of_dvd_mul_left h

-- (C1) for `γ ∈ Γ₀(N) ⊓ Γ(p)`: `δ = 1 + A X adj(A)` for `γ = 1 + p X`.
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
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N ⊓ pmGamma p) :
    ∃ δ ∈ Gamma0 N, A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A := by
  obtain ⟨h0, h | h⟩ := hγ
  · exact exists_Gamma0_mul_eq_of_mem_Gamma hA hdet hp hpN h0 h
  · obtain ⟨δ, hδ, e⟩ := exists_Gamma0_mul_eq_of_mem_Gamma hA hdet hp hpN (neg_mem_Gamma0 h0) h
    refine ⟨-δ, neg_mem_Gamma0 hδ, ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [← e, neg_neg]

-- The conjugate of `Γ₀(N) ⊓ ±Γ(p)` by an upper triangular integral `A` of determinant `p`, for a
-- prime `p` not dividing `N`, lies in `Γ₀(N)`.
theorem conjByIntMatrix_le_Gamma0 (hA : A 1 0 = 0) (hdet : A.det = p) (hp : p.Prime)
    (hpN : ¬ p ∣ N) : conjByIntMatrix A (Gamma0 N ⊓ pmGamma p) ≤ Gamma0 N := by
  rintro δ ⟨γ, hγ, e⟩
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

-- (C2) for `δ ∈ Γ₀(N) ⊓ Γ(p²)`: `γ = 1 + p adj(A) Y A` for `δ = 1 + p² Y`.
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
-- the conjugate of `Γ₀(N) ⊓ ±Γ(p)` by `A` contains `Γ₀(N) ⊓ ±Γ(p²)`.
theorem le_conjByIntMatrix (hA : A 1 0 = 0) (hdet : A.det = p) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    Gamma0 N ⊓ pmGamma (p ^ 2) ≤ conjByIntMatrix A (Gamma0 N ⊓ pmGamma p) := by
  rintro δ ⟨h0, h | h⟩
  · obtain ⟨γ, ⟨hγ0, hγ⟩, e⟩ := exists_mul_eq_of_mem_Gamma hA hdet hp hpN h0 h
    exact ⟨γ, ⟨hγ0, Or.inl hγ⟩, e⟩
  · obtain ⟨γ, ⟨hγ0, hγ⟩, e⟩ := exists_mul_eq_of_mem_Gamma hA hdet hp hpN (neg_mem_Gamma0 h0) h
    refine ⟨-γ, ⟨neg_mem_Gamma0 hγ0, Or.inr (by simpa using hγ)⟩, ?_⟩
    simp only [SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul] at e ⊢
    rw [e, neg_neg]

end CongruenceSubgroup
