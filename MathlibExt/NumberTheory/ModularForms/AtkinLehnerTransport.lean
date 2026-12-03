/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Invariants
public import MathlibExt.NumberTheory.ModularForms.OldForms
public import MathlibExt.NumberTheory.ModularForms.SlashRepGammaN
public import MathlibExt.NumberTheory.ModularForms.SlashInvariantGammaN
public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.ZModLowerTriangular

/-!
# Moving cusp forms between `Γ₀(N)` and `Γ(N)`

For the proof of the Atkin-Lehner main lemma in D. Carlton, *On a Result of Atkin and Lehner*,
arXiv:math/9903131, §2: a cusp form `f` for `Γ₀(N)` gives the cusp form `f ∣ diag(N, 1)⁻¹` for
`Γ(N)` (`CuspForm.toGammaN`), and a cusp form `g` for `Γ(N)` fixed by the integral matrices with
`M ∣ b` gives `g ∣ diag(M, 1)` for `Γ₀(M)` (`CuspForm.ofGammaNUpper`). For `N ≠ 0` and a prime
`p ∣ N`, the element `!![1, N / p; 0, 1]` of `SL(2, ZMod N)` has order `p`
(`CuspForm.orderOf_upperUnipotentZMod`).
-/

@[expose] public section

open Matrix CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace ModularForm

-- `diag(a b, 1) = diag(a, 1) * diag(b, 1)`. (Not to be confused with the coset relations
-- `ModularForm.HeckeSlashInvariance.heckeDiagMatrix_mul_of_eq` and its primed variant.)
theorem heckeDiagMatrix_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    heckeDiagMatrix (a * b) = heckeDiagMatrix a * heckeDiagMatrix b := by
  apply Units.ext
  rw [Units.val_mul, val_heckeDiagMatrix (mul_ne_zero ha hb), val_heckeDiagMatrix ha,
    val_heckeDiagMatrix hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem val_upperRightHom (t : ℝ) :
    (GeneralLinearGroup.upperRightHom t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] := by
  rw [GeneralLinearGroup.upperRightHom_apply]

-- Slashing by the real translation `upperRightHom t` translates the argument by `t`.
theorem slash_upperRightHom_apply (k : ℤ) (t : ℝ) (F : ℍ → ℂ) (τ : ℍ) :
    (F ∣[k] GeneralLinearGroup.upperRightHom t) τ = F (t +ᵥ τ) := by
  have hdet1 : ((GeneralLinearGroup.upperRightHom t).det : ℝ) = 1 := by
    rw [GeneralLinearGroup.val_det_apply, val_upperRightHom, det_fin_two_of]
    ring
  have hdet : 0 < ((GeneralLinearGroup.upperRightHom t).det : ℝ) := hdet1 ▸ one_pos
  have hσ : σ (GeneralLinearGroup.upperRightHom t) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left hdet]
  have hden : denom (GeneralLinearGroup.upperRightHom t) τ = 1 := by simp [denom]
  have hsmul : GeneralLinearGroup.upperRightHom t • τ = t +ᵥ τ := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hdet, coe_vadd, hden, div_one]
    simp [num, add_comm]
  rw [slash_apply, hσ, hdet1, hden, hsmul]
  simp

-- `upperRightHom t * diag(N, 1) = diag(N, 1) * upperRightHom (t / N)`.
theorem upperRightHom_mul_heckeDiagMatrix {N : ℕ} (hN : N ≠ 0) (t : ℝ) :
    GeneralLinearGroup.upperRightHom t * heckeDiagMatrix N =
      heckeDiagMatrix N * GeneralLinearGroup.upperRightHom (t / N) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_upperRightHom, val_upperRightHom,
    val_heckeDiagMatrix hN]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

private theorem mapGL_coe (s : SL(2, ℤ)) :
    ((SpecialLinearGroup.mapGL ℝ s : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      = (s : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ) := rfl

-- An integral matrix with `M ∣ b` is conjugated into `Γ₀(M)` by `diag(M, 1)`.
theorem exists_mapGL_mul_heckeDiagMatrix {M : ℕ} (hM : M ≠ 0) {γ : SL(2, ℤ)}
    (hγ : (M : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) :
    ∃ δ ∈ Gamma0 M, SpecialLinearGroup.mapGL ℝ γ * heckeDiagMatrix M =
      heckeDiagMatrix M * SpecialLinearGroup.mapGL ℝ δ := by
  obtain ⟨b, hb⟩ := hγ
  have hdet := γ.det_coe
  rw [det_fin_two] at hdet
  have hdetδ : Matrix.det !![(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, b;
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * M, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1] = 1 := by
    rw [det_fin_two_of]
    linear_combination hdet + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * hb
  set δ : SL(2, ℤ) := ⟨_, hdetδ⟩
  refine ⟨δ, Gamma0_mem.mpr (by simp [δ]), ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_coe γ, mapGL_coe δ, val_heckeDiagMatrix hM]
  have hδm : (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, b;
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * M, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1] := rfl
  rw [hδm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
  ring

-- Conversely `diag(M, 1)` conjugates `Γ₀(M)` into integral matrices with `M ∣ b`.
theorem exists_heckeDiagMatrix_mul_mapGL {M : ℕ} (hM : M ≠ 0) {δ : SL(2, ℤ)}
    (hδ : δ ∈ Gamma0 M) :
    ∃ γ : SL(2, ℤ), (M : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ∧
      heckeDiagMatrix M * SpecialLinearGroup.mapGL ℝ δ =
        SpecialLinearGroup.mapGL ℝ γ * heckeDiagMatrix M := by
  obtain ⟨c, hcM⟩ : (M : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
  have hdet := δ.det_coe
  rw [det_fin_two] at hdet
  have hdetγ : Matrix.det !![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      M * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1] = 1 := by
    rw [det_fin_two_of]
    linear_combination hdet + (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * hcM
  set γ : SL(2, ℤ) := ⟨_, hdetγ⟩
  refine ⟨γ, ⟨(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, by simp [γ]⟩, ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_coe γ, mapGL_coe δ, val_heckeDiagMatrix hM]
  have hγm : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      M * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1] := rfl
  rw [hγm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hcM] <;> ring

end ModularForm

namespace CuspForm

variable {k : ℤ}

private theorem slash_SL_eq (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[k] γ = F ∣[k] SpecialLinearGroup.mapGL ℝ γ := by
  rw [SpecialLinearGroup.mapGL.eq_1, algebraMap_int_eq, MonoidHom.comp_apply, SL_slash]

-- `f ∣ diag(N, 1)⁻¹` is invariant under the integral matrices with `N ∣ b`.
theorem slash_heckeDiagMatrix_inv_slash_of_dvd {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) k)
    {γ : SL(2, ℤ)} (hγ : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) :
    (⇑f ∣[k] (heckeDiagMatrix N)⁻¹) ∣[k] γ = ⇑f ∣[k] (heckeDiagMatrix N)⁻¹ := by
  obtain ⟨δ, hδ, hrel⟩ := exists_mapGL_mul_heckeDiagMatrix (NeZero.ne N) hγ
  have hrel' : (heckeDiagMatrix N)⁻¹ * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * (heckeDiagMatrix N)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hrel, mul_assoc, mul_inv_cancel, mul_one]
  rw [slash_SL_eq, ← SlashAction.slash_mul, hrel', SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map.mpr ⟨δ, hδ, rfl⟩)]

-- `(W ∣ diag(N, 1)⁻¹) ∣ T ^ m = (W ∣ upperRightHom (m / N)) ∣ diag(N, 1)⁻¹`.
theorem slash_heckeDiagMatrix_inv_slash_T_zpow {N : ℕ} (hN : N ≠ 0) (W : ℍ → ℂ) (m : ℤ) :
    (W ∣[k] (heckeDiagMatrix N)⁻¹) ∣[k] (ModularGroup.T ^ m) =
      (W ∣[k] GeneralLinearGroup.upperRightHom ((m : ℝ) / N)) ∣[k] (heckeDiagMatrix N)⁻¹ := by
  have hT : SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m) =
      GeneralLinearGroup.upperRightHom (m : ℝ) := by
    simp only [Units.ext_iff, SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow]
  have hrel : (heckeDiagMatrix N)⁻¹ * GeneralLinearGroup.upperRightHom (m : ℝ) =
      GeneralLinearGroup.upperRightHom ((m : ℝ) / N) * (heckeDiagMatrix N)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← upperRightHom_mul_heckeDiagMatrix hN, mul_assoc,
      mul_inv_cancel, mul_one]
  rw [slash_SL_eq, hT, ← SlashAction.slash_mul, hrel, SlashAction.slash_mul]

-- Γ(N) ≤ diag(N, 1) Γ₀(N) diag(N, 1)⁻¹ as subgroups of GL(2, ℝ):
-- diag(N, 1)⁻¹ γ diag(N, 1) ∈ Γ₀(N) for γ ∈ Γ(N).
theorem Gamma_le_toConjAct_smul_Gamma0 (N : ℕ) [NeZero N] :
    (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct ((heckeDiagMatrix N)⁻¹)⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  intro x hx
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
  simp only [map_inv, inv_inv, ConjAct.ofConjAct_toConjAct]
  have hdvd : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Gamma_mem.mp hγ).2.1
  obtain ⟨δ, hδ, hrel⟩ := exists_mapGL_mul_heckeDiagMatrix (NeZero.ne N) hdvd
  refine Subgroup.mem_map.mpr ⟨δ, hδ, ?_⟩
  rw [mul_assoc, hrel, ← mul_assoc, inv_mul_cancel, one_mul]

-- The cusp form `f ∣ diag(N, 1)⁻¹` for `Γ(N)` attached to a cusp form `f` for `Γ₀(N)`.
noncomputable def toGammaN {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) k) :
    CuspForm (Gamma N) k :=
  CuspForm.restrict (Gamma_le_toConjAct_smul_Gamma0 N) (CuspForm.translate f (heckeDiagMatrix N)⁻¹)

theorem coe_toGammaN {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) k) :
    ⇑(toGammaN f) = ⇑f ∣[k] (heckeDiagMatrix N)⁻¹ := by
  rw [toGammaN, coe_restrict, coe_translate]

-- `toGammaN f` is fixed by every subgroup of the lower-triangular group of `SL(2, ZMod N)`.
theorem toGammaN_mem_invariants {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) k)
    {S : Subgroup SL(2, ZMod N)} (hS : S ≤ SpecialLinearGroup.lowerTriangularZMod N) :
    toGammaN f ∈ Representation.invariants ((gammaNRep N k).comp S.subtype) := by
  rw [Representation.mem_invariants]
  rintro ⟨g, hg⟩
  obtain ⟨γ, rfl⟩ := SpecialLinearGroup.map_intCastRingHom_zmod_surjective N g
  have h01 : (N : ℤ) ∣ ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
    have hinv : SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ⁻¹ ∈ S := by
      rw [map_inv]
      exact S.inv_mem hg
    have h := SpecialLinearGroup.mem_lowerTriangularZMod.mp (hS hinv)
    rw [SpecialLinearGroup.map_apply_coe] at h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using h
  apply DFunLike.coe_injective
  change ⇑(gammaNRep N k (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) (toGammaN f)) = _
  rw [coe_gammaNRep_map, coe_toGammaN, slash_heckeDiagMatrix_inv_slash_of_dvd f h01]

-- The integral matrices with `M ∣ b` as the preimage of the lower-triangular group.
theorem mem_comap_lowerTriangularZMod_iff {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ (SpecialLinearGroup.lowerTriangularZMod M).comap
        (SpecialLinearGroup.map (Int.castRingHom (ZMod M))) ↔
      (M : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
  rw [Subgroup.mem_comap, SpecialLinearGroup.mem_lowerTriangularZMod,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

-- `Γ₀(M) ≤ diag(M, 1)⁻¹ {M ∣ b} diag(M, 1)` as subgroups of `GL(2, ℝ)`.
theorem Gamma0_le_toConjAct_smul_comap {M : ℕ} (hM : M ≠ 0) :
    (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤ ConjAct.toConjAct (heckeDiagMatrix M)⁻¹ •
      (((SpecialLinearGroup.lowerTriangularZMod M).comap
        (SpecialLinearGroup.map (Int.castRingHom (ZMod M))) : Subgroup SL(2, ℤ)) :
          Subgroup (GL (Fin 2) ℝ)) := by
  intro x hx
  obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
  simp only [map_inv, inv_inv, ConjAct.ofConjAct_toConjAct]
  obtain ⟨γ, hγ, hrel⟩ := exists_heckeDiagMatrix_mul_mapGL hM hδ
  refine Subgroup.mem_map.mpr ⟨γ, mem_comap_lowerTriangularZMod_iff.mpr hγ, ?_⟩
  rw [hrel, mul_assoc, mul_inv_cancel, mul_one]

-- A cusp form `g` for `Γ(N)` invariant under the integral matrices with `M ∣ b` gives the
-- cusp form `g ∣ diag(M, 1)` for `Γ₀(M)`.
noncomputable def ofGammaNUpper {N M : ℕ} [NeZero N] (hM : M ≠ 0) (g : CuspForm (Gamma N) k)
    (hg : ∀ γ : SL(2, ℤ), (M : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 → ⇑g ∣[k] γ = ⇑g) :
    CuspForm (Gamma0 M) k :=
  CuspForm.restrict (Gamma0_le_toConjAct_smul_comap hM)
    (CuspForm.translate (ofSlashInvariant g fun γ hγ => hg γ
      (mem_comap_lowerTriangularZMod_iff.mp hγ)) (heckeDiagMatrix M))

theorem coe_ofGammaNUpper {N M : ℕ} [NeZero N] (hM : M ≠ 0) (g : CuspForm (Gamma N) k)
    (hg : ∀ γ : SL(2, ℤ), (M : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 → ⇑g ∣[k] γ = ⇑g) :
    ⇑(ofGammaNUpper hM g hg) = ⇑g ∣[k] heckeDiagMatrix M := by
  rw [ofGammaNUpper, coe_restrict, coe_translate, coe_ofSlashInvariant]

-- The element `!![1, N / p; 0, 1]` of `SL(2, ZMod N)`, as the image of `T ^ (N / p)`.
noncomputable def upperUnipotentZMod (N p : ℕ) : SL(2, ZMod N) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (ModularGroup.T ^ ((N / p : ℕ) : ℤ))

theorem coe_upperUnipotentZMod (N p : ℕ) :
    (upperUnipotentZMod N p : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![1, ((N / p : ℕ) : ZMod N); 0, 1] := by
  rw [upperUnipotentZMod, SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-Int.natCast_ediv]

theorem upperUnipotentZMod_pow (N p b : ℕ) :
    upperUnipotentZMod N p ^ b = SpecialLinearGroup.map (Int.castRingHom (ZMod N))
      (ModularGroup.T ^ ((b * (N / p) : ℕ) : ℤ)) := by
  rw [upperUnipotentZMod, ← map_pow, ← zpow_natCast, ← _root_.zpow_mul]
  congr 2
  rw [Nat.cast_mul, mul_comm]

private theorem T_zpow_mem_Gamma_iff {N : ℕ} (m : ℕ) :
    ModularGroup.T ^ (m : ℤ) ∈ Gamma N ↔ N ∣ m := by
  rw [Gamma_mem, ModularGroup.coe_T_zpow]
  simp [ZMod.natCast_eq_zero_iff]

theorem orderOf_upperUnipotentZMod {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N) :
    orderOf (upperUnipotentZMod N p) = p := by
  have : Fact p.Prime := Fact.mk hp
  apply orderOf_eq_prime
  · rw [upperUnipotentZMod_pow, ← Gamma_mem', T_zpow_mem_Gamma_iff, Nat.mul_div_cancel' hpN]
  · intro h
    rw [upperUnipotentZMod, ← Gamma_mem', T_zpow_mem_Gamma_iff] at h
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
    exact absurd (Nat.le_of_dvd hpos h) (not_le.mpr (Nat.div_lt_self hN hp.one_lt))

end CuspForm
