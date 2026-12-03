/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorTranslation

/-!
# Torsion points of an abelian variety and the Galois action on them

Let `A` be an abelian scheme over a field `k`, `K/k` an extension and `σ ∈ Aut(K/k)`. The
`K`-points `b : 𝟙 ⟶ A_K` of `A_K` form a commutative group, and `A_n(K)` (`torsionPoints`) is its
subgroup of points killed by `n`, Mathlib's `AddSubgroup.torsionBy` of the group written
additively; a point lies in it exactly when multiplication by `n` on `A_K` kills it.

Galois conjugation of points `b ↦ σb` (`galoisConjugatePoint`, which applies `σ` to coordinates)
is a left action by group automorphisms (`galoisPointEquiv`), and so restricts to the action
`s : A_n(K) ≃ A_n(K)` of `σ` (`galoisTorsionEquiv`). Multiplication by `n` is invariant under
translation by an `n`-torsion point: `n ∘ t_a = n` (`mulRight_comp_multiplication`).

These are the group-theoretic inputs of item 2 of the page on the Galois conjugation of the
covering given by multiplication by `n`, in which `A_n(K)` acts on that covering by translations
and `s` twists the action.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes

attribute [local instance] Functor.monObjObj

universe u

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k)))

local notation "specσ" σ => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (AlgEquiv.toAlgHom σ)))
local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "nK" => AbelianScheme.multiplication (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "eT" => Equiv.symm (Adjunction.homEquiv (Over.mapPullbackAdj (fieldMap k K))
  (𝟙_ (Over (Spec (CommRingCat.of K)))) (AbelianScheme.model A))

/-- The group `A_n(K)` of `K`-points of `A_K` killed by `n`: Mathlib's `AddSubgroup.torsionBy` of
the commutative group of `K`-points `𝟙 ⟶ A_K`, written additively. -/
abbrev torsionPoints (n : ℤ) : AddSubgroup (Additive (pt)) :=
  AddSubgroup.torsionBy _ n

-- Multiplication by `n` on a `K`-point is its `n`-th power.
theorem comp_multiplication (b : pt) (n : ℤ) : b ≫ nK n = b ^ n :=
  (GrpObj.comp_zpow b (𝟙 _) n).trans (congrArg (· ^ n) (Category.comp_id b))

-- A `K`-point lies in `A_n(K)` exactly when multiplication by `n` kills it.
theorem mem_torsionPoints_iff (n : ℤ) (b : pt) :
    Additive.ofMul b ∈ torsionPoints K A n ↔ b ≫ nK n = 1 := by
  rw [comp_multiplication]
  exact Submodule.mem_torsionBy_iff _ _

-- `Spec σ` as an endomorphism of `Spec K` over `Spec k`.
private def specσOver (σ : K ≃ₐ[k] K) :
    (Over.map (fieldMap k K)).obj (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶
      (Over.map (fieldMap k K)).obj (𝟙_ (Over (Spec (CommRingCat.of K)))) :=
  Over.homMk (specσ σ) (by
    change (specσ σ) ≫ fieldMap k K = fieldMap k K
    exact specσ_comp_fieldMap K σ)

-- The transpose of `σb` along `Over.map ⊣ Over.pullback` is `Spec σ` followed by that of `b`.
private theorem transpose_galoisConjugatePoint (σ : K ≃ₐ[k] K) (b : pt) :
    eT (galoisConjugatePoint K A σ b) = specσOver K σ ≫ eT b :=
  Over.OverMorphism.ext <| (transpose_left K A _).trans
    ((galoisConjugatePoint_left_fst K A σ b).trans
      (congrArg ((specσ σ) ≫ ·) (transpose_left K A b).symm))

-- Galois conjugation of `K`-points is multiplicative.
theorem galoisConjugatePoint_mul (σ : K ≃ₐ[k] K) (b c : pt) :
    galoisConjugatePoint K A σ (b * c) =
      galoisConjugatePoint K A σ b * galoisConjugatePoint K A σ c := by
  apply (eT).injective
  exact (transpose_galoisConjugatePoint K A σ _).trans
    ((congrArg (specσOver K σ ≫ ·)
      ((Over.mapPullbackAdj (fieldMap k K)).homEquiv_symm_mul b c)).trans
    ((comp_mul _ _ _).trans
    ((congrArg₂ (· * ·) (transpose_galoisConjugatePoint K A σ b).symm
      (transpose_galoisConjugatePoint K A σ c).symm).trans
    ((Over.mapPullbackAdj (fieldMap k K)).homEquiv_symm_mul _ _).symm)))

-- Galois conjugation of `K`-points is a left action: `σ(τb) = (στ)b`.
theorem galoisConjugatePoint_galoisConjugatePoint (σ τ : K ≃ₐ[k] K) (b : pt) :
    galoisConjugatePoint K A σ (galoisConjugatePoint K A τ b) =
      galoisConjugatePoint K A (σ * τ) b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h : (specσ σ) ≫ (specσ τ) = specσ (σ * τ) :=
      (Spec.map_comp _ _).symm.trans (congrArg Spec.map rfl)
    exact (galoisConjugatePoint_left_fst K A σ _).trans
      ((congrArg ((specσ σ) ≫ ·) (galoisConjugatePoint_left_fst K A τ b)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left ≫ pullback.fst _ _) h).trans
      (galoisConjugatePoint_left_fst K A (σ * τ) b).symm)))
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

-- The identity of `K` fixes every `K`-point.
theorem galoisConjugatePoint_one_left (b : pt) : galoisConjugatePoint K A 1 b = b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (galoisConjugatePoint_left_fst K A 1 b).trans
      ((congrArg (· ≫ b.left ≫ pullback.fst _ _) (Spec.map_id _)).trans (Category.id_comp _))
  · exact (pullback.lift_snd _ _ _).trans (Over.w b).symm

/-- The action of `σ ∈ Aut(K/k)` on the `K`-points of `A_K`, `b ↦ σb` (`galoisConjugatePoint`,
which applies `σ` to coordinates), as a group automorphism; its inverse is the action of `σ⁻¹`. -/
def galoisPointEquiv (σ : K ≃ₐ[k] K) : (pt) ≃* (pt) where
  toFun := galoisConjugatePoint K A σ
  invFun := galoisConjugatePoint K A σ⁻¹
  left_inv b := (galoisConjugatePoint_galoisConjugatePoint K A _ _ b).trans
    (by rw [inv_mul_cancel, galoisConjugatePoint_one_left])
  right_inv b := (galoisConjugatePoint_galoisConjugatePoint K A _ _ b).trans
    (by rw [mul_inv_cancel, galoisConjugatePoint_one_left])
  map_mul' := galoisConjugatePoint_mul K A σ

/-- The action `s` of `σ ∈ Aut(K/k)` on the group `A_n(K)` of `n`-torsion `K`-points of `A_K`:
the restriction of Galois conjugation of points (`galoisPointEquiv`), which preserves `A_n(K)`. -/
def galoisTorsionEquiv (σ : K ≃ₐ[k] K) (n : ℤ) : torsionPoints K A n ≃+ torsionPoints K A n :=
  let e := MulEquiv.toAdditive (galoisPointEquiv K A σ)
  (e.addSubgroupMap (torsionPoints K A n)).trans (AddEquiv.addSubgroupCongr (by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (Submodule.mem_torsionBy_iff _ _).2 (by
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 hy, map_zero])
    · intro y hy
      refine ⟨e.symm y, (Submodule.mem_torsionBy_iff _ _).2 ?_, e.apply_symm_apply y⟩
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 hy, map_zero]))

-- The action `s` is Galois conjugation of points.
@[simp]
theorem galoisTorsionEquiv_apply (σ : K ≃ₐ[k] K) (n : ℤ) (b : torsionPoints K A n) :
    (galoisTorsionEquiv K A σ n b : Additive (pt)).toMul =
      galoisConjugatePoint K A σ (b : Additive (pt)).toMul :=
  rfl

-- The inverse of the action `s` of `σ` is Galois conjugation by `σ⁻¹`.
@[simp]
theorem galoisTorsionEquiv_symm_apply (σ : K ≃ₐ[k] K) (n : ℤ) (b : torsionPoints K A n) :
    ((galoisTorsionEquiv K A σ n).symm b : Additive (pt)).toMul =
      galoisConjugatePoint K A σ⁻¹ (b : Additive (pt)).toMul :=
  rfl

/-- **Multiplication by `n` is invariant under translation by an `n`-torsion point.** For a
`K`-point `a` of `A_K` with `a ^ n = 1`, the translation `t_a` (`GrpObj.mulRight a`) satisfies
`n_{A_K} ∘ t_a = n_{A_K}`. -/
theorem mulRight_comp_multiplication (n : ℤ) (a : pt) (ha : a ^ n = 1) :
    (GrpObj.mulRight a).hom ≫ nK n = nK n := by
  change _ ≫ 𝟙 AK ^ n = 𝟙 AK ^ n
  rw [GrpObj.comp_zpow, Category.comp_id, mulRight_hom_eq, mul_zpow, ← GrpObj.comp_zpow, ha,
    comp_one, _root_.mul_one]

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
