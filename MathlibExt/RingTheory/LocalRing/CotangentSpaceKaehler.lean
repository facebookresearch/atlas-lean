/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# The cotangent space of a local algebra with residue field `k`

Let `R` be a local `k`-algebra whose residue field is `k`. Then the cotangent space `𝔪/𝔪²` of `R`
is the fibre `κ ⊗_R Ω_{R/k}` of the Kähler differentials at the closed point: the map
`m ↦ 1 ⊗ dm` of the conormal sequence is surjective, since `Ω_{κ/k} = 0`, and it has the left
inverse induced by the derivation `r ↦ [r - c(r)]`, where `c(r) ∈ k` lifts the residue of `r`.

## Main results

* `IsLocalRing.cotangentSpaceEquivTensorKaehler`.
* `IsLocalRing.rank_cotangentSpace_eq_rank_tensorKaehler`.
* `IsLocalRing.finrank_cotangentSpace_eq_finrank_tensorKaehler`.

Reference: the Stacks project, version of 14 July 2026 (commit `4ac4815`), Tag 0B2E (the algebra
step of its proof, for a local ring with residue field `k`).
-/

@[expose] public noncomputable section

namespace IsLocalRing

open KaehlerDifferential TensorProduct

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

namespace CotangentSpaceKaehler

variable (hres : Function.Surjective (algebraMap k (ResidueField R)))

-- The `k`-algebra map `c : R → k` sending `r` to the scalar `c(r) ∈ k` with the same residue as
-- `r`: the residue map `R → κ` followed by the inverse of the isomorphism `k ≃ κ`.
def lift : R →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ResidueField R))
      ⟨(algebraMap k (ResidueField R)).injective, hres⟩).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k R (ResidueField R))

lemma algebraMap_lift (r : R) : algebraMap k (ResidueField R) (lift hres r) = residue R r :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ResidueField R))
    ⟨(algebraMap k (ResidueField R)).injective, hres⟩).apply_symm_apply (residue R r)

lemma lift_eq_iff (r : R) (c : k) :
    lift hres r = c ↔ residue R r = algebraMap k (ResidueField R) c := by
  rw [← algebraMap_lift hres r]
  exact ⟨fun h => h ▸ rfl, fun h => (algebraMap k (ResidueField R)).injective h⟩

private lemma residue_algebraMap (c : k) :
    residue R (algebraMap k R c) = algebraMap k (ResidueField R) c :=
  (IsScalarTower.algebraMap_apply k R (ResidueField R) c).symm

lemma lift_of_mem {m : R} (hm : m ∈ maximalIdeal R) : lift hres m = 0 := by
  rw [lift_eq_iff, map_zero, residue_eq_zero_iff]
  exact hm

lemma sub_lift_mem (r : R) : r - algebraMap k R (lift hres r) ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, residue_algebraMap, algebraMap_lift, sub_self]

-- The class `[r - c(r)]` in `𝔪/𝔪²`.
def toFun (r : R) : CotangentSpace R :=
  (maximalIdeal R).toCotangent ⟨r - algebraMap k R (lift hres r), sub_lift_mem hres r⟩

-- `r ↦ [r - c(r)]` is a `k`-derivation of `R` into `𝔪/𝔪²`.
def derivation : Derivation k R (CotangentSpace R) where
  toFun := toFun hres
  map_add' r s := by
    simp only [toFun, ← map_add]
    congr 1
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  map_smul' c r := by
    simp only [toFun, RingHom.id_apply]
    rw [← algebraMap_smul R c ((maximalIdeal R).toCotangent _),
      ← (maximalIdeal R).toCotangent.map_smul (algebraMap k R c)]
    congr 1
    ext
    simp only [Submodule.coe_smul, smul_eq_mul, Algebra.smul_def, map_mul, AlgHom.commutes,
      Algebra.algebraMap_self_apply]
    ring
  map_one_eq_zero' := by
    change toFun hres 1 = 0
    simp only [toFun]
    rw [← map_zero (maximalIdeal R).toCotangent]
    congr 1
    ext
    simp only [map_one, sub_self, ZeroMemClass.coe_zero]
  leibniz' r s := by
    change toFun hres (r * s) = r • toFun hres s + s • toFun hres r
    simp only [toFun, ← map_smul, ← map_add]
    rw [Ideal.toCotangent_eq]
    have h := Ideal.mul_mem_mul (sub_lift_mem hres r) (sub_lift_mem hres s)
    rw [← pow_two] at h
    convert neg_mem h using 1
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, map_mul]
    ring

lemma derivation_of_mem (m : maximalIdeal R) :
    derivation hres (m : R) = (maximalIdeal R).toCotangent m := by
  change toFun hres (m : R) = _
  simp only [toFun]
  congr 1
  ext
  simp only [lift_of_mem hres m.2, map_zero, sub_zero]

lemma maximalIdeal_le_comap_ker :
    maximalIdeal R ≤ (RingHom.ker (algebraMap R (ResidueField R))).comap (AlgHom.id R R) :=
  fun x hx => (residue_eq_zero_iff x).2 hx

-- The map `[m] ↦ 1 ⊗ dm` of the conormal sequence.
def toTensor : CotangentSpace R →ₗ[R] ResidueField R ⊗[R] Ω[R⁄k] :=
  kerCotangentToTensor k R (ResidueField R) ∘ₗ
    Ideal.mapCotangent _ _ (AlgHom.id R R) (maximalIdeal_le_comap_ker (R := R))

lemma toTensor_toCotangent (m : maximalIdeal R) :
    toTensor (k := k) ((maximalIdeal R).toCotangent m) = 1 ⊗ₜ D k R (m : R) := by
  simp only [toTensor, LinearMap.comp_apply, Ideal.mapCotangent_toCotangent]
  exact kerCotangentToTensor_toCotangent k R (ResidueField R) _

-- The left inverse `x ⊗ dr ↦ x • [r - c(r)]`.
def ofTensor : ResidueField R ⊗[R] Ω[R⁄k] →ₗ[R] CotangentSpace R :=
  (LinearMap.liftBaseChange (ResidueField R)
    (derivation hres).liftKaehlerDifferential).restrictScalars R

lemma ofTensor_toTensor (v : CotangentSpace R) : ofTensor hres (toTensor v) = v := by
  obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  rw [toTensor_toCotangent]
  simp only [ofTensor, LinearMap.restrictScalars_apply, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, derivation_of_mem]

include hres in
lemma toTensor_surjective : Function.Surjective (toTensor (k := k) (R := R)) := by
  have hK : Function.Surjective (kerCotangentToTensor k R (ResidueField R)) := by
    rw [← LinearMap.range_eq_top,
      range_kerCotangentToTensor k R (ResidueField R) residue_surjective]
    have : Subsingleton Ω[ResidueField R⁄k] := subsingleton_of_surjective k _ hres
    ext x
    simp only [Submodule.restrictScalars_mem, LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hM : Function.Surjective (Ideal.mapCotangent (R := R) _ _ (AlgHom.id R R)
      (maximalIdeal_le_comap_ker (R := R))) := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := (RingHom.ker (algebraMap R (ResidueField R))).toCotangent_surjective y
    exact ⟨(maximalIdeal R).toCotangent ⟨x, (residue_eq_zero_iff x).1 hx⟩,
      Ideal.mapCotangent_toCotangent _ _ _ _ _⟩
  exact hK.comp hM

end CotangentSpaceKaehler

open CotangentSpaceKaehler in
/-- If the structure map `k → κ` of a local `k`-algebra `R` to its residue field `κ` is
surjective, then the cotangent space `𝔪/𝔪²` of `R` is isomorphic, as an `R`-module, to the fibre
`κ ⊗_R Ω_{R/k}` of the Kähler differentials of `R` over `k` at the closed point, by the map
sending the class of `m ∈ 𝔪` to `1 ⊗ dm`. -/
def cotangentSpaceEquivTensorKaehler (hres : Function.Surjective (algebraMap k (ResidueField R))) :
    CotangentSpace R ≃ₗ[R] ResidueField R ⊗[R] Ω[R⁄k] :=
  LinearEquiv.ofBijective toTensor
    ⟨Function.LeftInverse.injective (ofTensor_toTensor hres), toTensor_surjective hres⟩

theorem cotangentSpaceEquivTensorKaehler_toCotangent
    (hres : Function.Surjective (algebraMap k (ResidueField R))) (m : maximalIdeal R) :
    cotangentSpaceEquivTensorKaehler hres ((maximalIdeal R).toCotangent m) =
      1 ⊗ₜ D k R (m : R) :=
  CotangentSpaceKaehler.toTensor_toCotangent (k := k) m

/-- If the structure map `k → κ` of a local `k`-algebra `R` to its residue field `κ` is
surjective, then `Module.rank k (𝔪/𝔪²)`, the dimension over `k` of the cotangent space of `R`,
equals `Module.rank κ (κ ⊗_R Ω_{R/k})`, the dimension over `κ` of the fibre of the Kähler
differentials of `R` over `k` at the closed point, as cardinals. -/
theorem rank_cotangentSpace_eq_rank_tensorKaehler
    (hres : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.rank k (CotangentSpace R) =
      Module.rank (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k]) := by
  set e := cotangentSpaceEquivTensorKaehler hres
  exact rank_eq_of_equiv_equiv (algebraMap k (ResidueField R)) e.toAddEquiv
    ⟨(algebraMap k (ResidueField R)).injective, hres⟩ fun c m => by
      change e (c • m) = algebraMap k (ResidueField R) c • e m
      rw [← algebraMap_smul R c m, map_smul, ← CotangentSpaceKaehler.residue_algebraMap,
        ← algebraMap_smul (ResidueField R) (algebraMap k R c) (e m)]
      rfl

/-- If the structure map `k → κ` of a local `k`-algebra `R` to its residue field `κ` is
surjective, then `Module.finrank k (𝔪/𝔪²)`, the dimension over `k` of the cotangent space of `R`,
equals `Module.finrank κ (κ ⊗_R Ω_{R/k})`, the dimension over `κ` of the fibre of the Kähler
differentials of `R` over `k`; each `finrank` is `0` for an infinite-dimensional space. -/
theorem finrank_cotangentSpace_eq_finrank_tensorKaehler
    (hres : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.finrank k (CotangentSpace R) =
      Module.finrank (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k]) := by
  simp only [Module.finrank, rank_cotangentSpace_eq_rank_tensorKaehler hres]

end IsLocalRing
