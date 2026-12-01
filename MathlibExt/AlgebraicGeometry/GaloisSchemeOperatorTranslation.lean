/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorMultiplication
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.AdjunctionHomMul

/-!
# Galois conjugation twists translations

Let `A` be an abelian scheme over a field `k`, `K/k` an extension and `σ ∈ Aut(K/k)`, and let
`α = id_A × Spec σ` be the automorphism of `A_K` (`galoisSchemeOperator`). For a `K`-point `b` of
`A_K`, let `σb` be its conjugate (`galoisConjugatePoint`): the `K`-point whose `A`-component is
`Spec σ` followed by that of `b`. Then `α ∘ t_{σb} = t_b ∘ α` for the translations `t_b`
(`GrpObj.mulRight b`) of `A_K` (`galoisSchemeOperator_comm_mulRight`). With
`galoisSchemeOperator_comm_multiplication`, this is item 1 of the page on the Galois conjugation of
the covering given by multiplication by `n`.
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
  (A : AbelianScheme (Spec (.of k))) (σ : K ≃ₐ[k] K)

local notation "specσ" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (AlgEquiv.toAlgHom σ)))
local notation "fstA" => pullback.fst (Comma.hom (AbelianScheme.model A)) (fieldMap k K)
local notation "sndA" => pullback.snd (Comma.hom (AbelianScheme.model A)) (fieldMap k K)
local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "eAs" => Equiv.symm (Adjunction.homEquiv (Over.mapPullbackAdj (fieldMap k K)) AK
  (AbelianScheme.model A))

-- `Spec σ` is a morphism over `Spec k`.
lemma specσ_comp_fieldMap : specσ ≫ fieldMap k K = fieldMap k K := by
  rw [fieldMap, ← Spec.map_comp]
  congr 1
  ext x
  exact σ.commutes x

/-- **The Galois conjugate of a point.** Let `A` be an abelian scheme over a field `k`, `K/k` a
field extension and `σ ∈ Aut(K/k)`. The conjugate `σb` of a `K`-point `b` of `A_K = A ×_k K`: its
`A`-component is `Spec σ` followed by the `A`-component of `b`, and its `Spec K`-component is the
identity. -/
def galoisConjugatePoint (b : 𝟙_ (Over (Spec (.of K))) ⟶ AK) : 𝟙_ (Over (Spec (.of K))) ⟶ AK :=
  Over.homMk (pullback.lift (specσ ≫ b.left ≫ fstA) (𝟙 _) (by
    have hb : b.left ≫ sndA = 𝟙 _ := Over.w b
    exact ((Category.assoc _ _ _).trans (congrArg (specσ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (b.left ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fieldMap k K) hb).trans (Category.id_comp _))))))).trans
      ((specσ_comp_fieldMap K σ).trans (Category.id_comp _).symm)))
    (pullback.lift_snd _ _ _)

/-- **The Galois operator over `Spec k`.** Let `A` be an abelian scheme over a field `k`, `K/k` a
field extension and `σ ∈ Aut(K/k)`. This is the endomorphism `α = id_A × Spec σ` of
`A_K = A ×_k K`, as a morphism over `Spec k`. -/
def galoisSchemeOperatorOver :
    (Over.map (fieldMap k K)).obj AK ⟶ (Over.map (fieldMap k K)).obj AK :=
  Over.homMk (galoisSchemeOperator A.model K σ)
    ((galoisSchemeOperator_snd_assoc A.model K σ (fieldMap k K)).trans
      (congrArg (sndA ≫ ·) (specσ_comp_fieldMap K σ)))

-- The `A`-component of a morphism `x` to `A_K` is the left of its transpose.
lemma transpose_left {U : Over (Spec (.of K))} (x : U ⟶ AK) :
    (((Over.mapPullbackAdj (fieldMap k K)).homEquiv U A.model).symm x).left = x.left ≫ fstA :=
  Over.mapPullbackAdj_homEquiv_symm_apply_left _ x

-- `α` fixes the transpose of the identity.
lemma transpose_one : galoisSchemeOperatorOver K A σ ≫ eAs (𝟙 AK) = eAs (𝟙 AK) :=
  Over.OverMorphism.ext <| (congrArg (galoisSchemeOperator A.model K σ ≫ ·)
    ((transpose_left K A (𝟙 AK)).trans (Category.id_comp _))).trans
    ((galoisSchemeOperator_fst A.model K σ).trans
      ((transpose_left K A (𝟙 AK)).trans (Category.id_comp _)).symm)

-- The transpose of the constant map with value a point `c`.
lemma transpose_toUnit_left (c : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    (eAs (toUnit AK ≫ c)).left = sndA ≫ c.left ≫ fstA :=
  (transpose_left K A (toUnit AK ≫ c)).trans (Category.assoc _ _ _)

-- The `A`-component of `σb`.
lemma galoisConjugatePoint_left_fst (b : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    (galoisConjugatePoint K A σ b).left ≫ fstA = specσ ≫ b.left ≫ fstA :=
  pullback.lift_fst _ _ _

-- `α` takes the transpose of the constant map `b` to that of `σb`.
lemma transpose_toUnit_conj (b : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    galoisSchemeOperatorOver K A σ ≫ eAs (toUnit AK ≫ b) =
      eAs (toUnit AK ≫ galoisConjugatePoint K A σ b) := by
  apply Over.OverMorphism.ext
  have e2 := transpose_toUnit_left K A b
  have e3 := galoisSchemeOperator_snd_assoc A.model K σ (b.left ≫ fstA)
  have e4 := galoisConjugatePoint_left_fst K A σ b
  have e5 := transpose_toUnit_left K A (galoisConjugatePoint K A σ b)
  exact ((congrArg (galoisSchemeOperator A.model K σ ≫ ·) e2).trans e3).trans
    ((congrArg (sndA ≫ ·) e4.symm).trans e5.symm)

-- A translation is the product of the identity and a constant map.
lemma mulRight_hom_eq (c : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    (GrpObj.mulRight c).hom = 𝟙 AK * (toUnit AK ≫ c) :=
  (GrpObj.mulRight_hom c).trans (Hom.mul_def _ _).symm

-- The transpose of a translation is a product of transposes.
lemma transpose_mulRight_eq (c : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    eAs (GrpObj.mulRight c).hom = eAs (𝟙 AK) * eAs (toUnit AK ≫ c) :=
  (congrArg (fun t => eAs t) (mulRight_hom_eq K A c)).trans
    ((Over.mapPullbackAdj (fieldMap k K)).homEquiv_symm_mul _ _)

-- The transposes of `t_{σb}` and of `t_b` differ by `α`.
lemma transpose_mulRight (b : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    eAs (GrpObj.mulRight (galoisConjugatePoint K A σ b)).hom =
      galoisSchemeOperatorOver K A σ ≫ eAs (GrpObj.mulRight b).hom :=
  (transpose_mulRight_eq K A _).trans ((congrArg₂ (· * ·) (transpose_one K A σ).symm
    (transpose_toUnit_conj K A σ b).symm).trans
    ((comp_mul _ _ _).symm.trans (congrArg (galoisSchemeOperatorOver K A σ ≫ ·)
      (transpose_mulRight_eq K A b).symm)))

/-- **Galois conjugation twists translations.** Let `A` be an abelian scheme over a field `k`, `K/k`
an extension and `σ ∈ Aut(K/k)`. The automorphism `α = id_A × Spec σ` of `A_K` and the translations
of `A_K` by a `K`-point `b` and by its conjugate `σb` satisfy `α ∘ t_{σb} = t_b ∘ α`. -/
theorem galoisSchemeOperator_comm_mulRight (b : 𝟙_ (Over (Spec (.of K))) ⟶ AK) :
    (GrpObj.mulRight (galoisConjugatePoint K A σ b)).hom.left ≫ galoisSchemeOperator A.model K σ =
      galoisSchemeOperator A.model K σ ≫ (GrpObj.mulRight b).hom.left := by
  have w : ∀ x : AK ⟶ AK, x.left ≫ sndA = sndA := fun x => Over.w x
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (galoisSchemeOperator_fst A.model K σ)).trans
      ((transpose_left K A _).symm.trans
      ((congrArg Over.Hom.left (transpose_mulRight K A σ b)).trans
      ((congrArg (galoisSchemeOperator A.model K σ ≫ ·) (transpose_left K A _)).trans
      (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (galoisSchemeOperator_snd A.model K σ)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ specσ) (w _)).trans
      ((galoisSchemeOperator_snd A.model K σ).symm.trans
      ((congrArg (galoisSchemeOperator A.model K σ ≫ ·) (w _)).symm.trans
      (Category.assoc _ _ _).symm)))))

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
