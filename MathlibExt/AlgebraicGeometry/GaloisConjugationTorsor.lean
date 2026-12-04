/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisTorsionPoints
public import MathlibExt.AlgebraicGeometry.SmallEtaleGaloisTorsor
public import MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

/-!
# Multiplication by `n` as a Galois covering, and the Galois action on its group

Let `A` be an abelian scheme over a field `k`, `K/k` an extension and `σ ∈ Aut(K/k)`, and let
`n_{A_K}` be multiplication by `n` on `A_K`. Translations by the `n`-torsion points
`A_n(K)` (Mathlib's `AddSubgroup.torsionBy`, denoted `A_[n]` in this file) lie over `n_{A_K}`, so
they give the morphism
`A_K × A_n(K) ⟶ A_K ×_{n, A_K, n} A_K`, `(y, a) ↦ (y, y + a)` (`translationPairing`).

* `MultiplicationGaloisCovering`: the hypothesis that `n_{A_K}` is a Galois covering with group
  `A_n(K)` acting by translations: étale, surjective, and `translationPairing` an isomorphism. This
  is item 1 of the page "Multiplication by n as a Galois covering", which rests on the theory of
  isogenies of abelian schemes; it is taken here as a hypothesis, as main does with
  `MultiplicativeNormalization` and `KummerExactness`.
* `multiplicationGaloisCovering`: under it, `n_{A_K}` as a Galois covering of `A_K` in the sense of
  `AlgebraicGeometry.Scheme.Etale.GaloisCovering`.
* `torsionModule` and `torsionModuleIso`: `A_n(K)` as a coefficient module of main's étale
  cohomology, and the action `s` of `σ` on it.

The helper `GaloisCovering.comp_smulLeft_comp` moves a precomposition and an equivariant
postcomposition through the action of a locally constant function on a Galois covering.

This is the first half of item 2 of the page on the Galois conjugation of the covering given by
multiplication by `n`; the class of this covering and its Galois conjugation follow.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Etale.GaloisCovering

universe u

variable {X : Scheme.{u}} {M : Type u} [AddCommGroup M] (G : GaloisCovering X M)

-- A precomposition and a postcomposition by an automorphism `Φ` of the covering that twists the
-- action by `τ` move into the action of a locally constant function.
theorem comp_smulLeft_comp {T T' : Over X} (h : T'.left ⟶ T.left) (p : T.left ⟶ G.P.left)
    (s : LocallyConstant T.left M) (Φ : G.P.left ⟶ G.P.left) (τ : M → M)
    (hΦ : ∀ a, (G.act a).left ≫ Φ = Φ ≫ (G.act (τ a)).left) :
    h ≫ G.smulLeft (T := T) p s ≫ Φ =
      G.smulLeft (T := T') (h ≫ p ≫ Φ) ((s.comap ⟨h, h.continuous⟩).map τ) := by
  refine eq_of_fiber_ι (T := T') (s.comap ⟨h, h.continuous⟩) fun a ↦ ?_
  let ι₁ := (Scheme.locallyConstantFiber (s.comap ⟨h, h.continuous⟩) a).ι
  have hr1 : Set.range (ι₁ ≫ h) ⊆ Set.range (Scheme.locallyConstantFiber s a).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : (s.comap ⟨h, h.continuous⟩) (ι₁ y) = a := (Scheme.Opens.range_ι _).subset ⟨y, rfl⟩
    exact hy
  have hr2 : Set.range ι₁ ⊆
      Set.range (Scheme.locallyConstantFiber ((s.comap ⟨h, h.continuous⟩).map τ) (τ a)).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : (s.comap ⟨h, h.continuous⟩) (ι₁ y) = a := (Scheme.Opens.range_ι _).subset ⟨y, rfl⟩
    exact congrArg τ hy
  have hl1 := IsOpenImmersion.lift_fac _ _ hr1
  have hl2 := IsOpenImmersion.lift_fac _ _ hr2
  have e1 : ι₁ ≫ h ≫ G.smulLeft p s ≫ Φ = ι₁ ≫ h ≫ p ≫ (G.act a).left ≫ Φ :=
    calc ι₁ ≫ h ≫ G.smulLeft p s ≫ Φ
        = (ι₁ ≫ h) ≫ G.smulLeft p s ≫ Φ := (Category.assoc _ _ _).symm
      _ = (IsOpenImmersion.lift _ _ hr1 ≫ (Scheme.locallyConstantFiber s a).ι) ≫
            G.smulLeft p s ≫ Φ := congrArg (· ≫ _) hl1.symm
      _ = IsOpenImmersion.lift _ _ hr1 ≫ ((Scheme.locallyConstantFiber s a).ι ≫
            G.smulLeft p s) ≫ Φ := by simp only [Category.assoc]
      _ = IsOpenImmersion.lift _ _ hr1 ≫ ((Scheme.locallyConstantFiber s a).ι ≫ p ≫
            (G.act a).left) ≫ Φ := by rw [G.ι_smulLeft]
      _ = (IsOpenImmersion.lift _ _ hr1 ≫ (Scheme.locallyConstantFiber s a).ι) ≫ p ≫
            (G.act a).left ≫ Φ := by simp only [Category.assoc]
      _ = (ι₁ ≫ h) ≫ p ≫ (G.act a).left ≫ Φ := congrArg (· ≫ _) hl1
      _ = ι₁ ≫ h ≫ p ≫ (G.act a).left ≫ Φ := Category.assoc _ _ _
  have e2 : ι₁ ≫ G.smulLeft (T := T') (h ≫ p ≫ Φ) ((s.comap ⟨h, h.continuous⟩).map τ) =
      ι₁ ≫ (h ≫ p ≫ Φ) ≫ (G.act (τ a)).left :=
    calc ι₁ ≫ G.smulLeft (T := T') (h ≫ p ≫ Φ) ((s.comap ⟨h, h.continuous⟩).map τ)
        = (IsOpenImmersion.lift _ _ hr2 ≫
            (Scheme.locallyConstantFiber ((s.comap ⟨h, h.continuous⟩).map τ) (τ a)).ι) ≫
              G.smulLeft (T := T') (h ≫ p ≫ Φ) ((s.comap ⟨h, h.continuous⟩).map τ) :=
          congrArg (· ≫ _) hl2.symm
      _ = IsOpenImmersion.lift _ _ hr2 ≫
            ((Scheme.locallyConstantFiber ((s.comap ⟨h, h.continuous⟩).map τ) (τ a)).ι ≫
              G.smulLeft (T := T') (h ≫ p ≫ Φ) ((s.comap ⟨h, h.continuous⟩).map τ)) :=
          Category.assoc _ _ _
      _ = IsOpenImmersion.lift _ _ hr2 ≫
            ((Scheme.locallyConstantFiber ((s.comap ⟨h, h.continuous⟩).map τ) (τ a)).ι ≫
              (h ≫ p ≫ Φ) ≫ (G.act (τ a)).left) := by rw [G.ι_smulLeft]
      _ = (IsOpenImmersion.lift _ _ hr2 ≫
            (Scheme.locallyConstantFiber ((s.comap ⟨h, h.continuous⟩).map τ) (τ a)).ι) ≫
              (h ≫ p ≫ Φ) ≫ (G.act (τ a)).left := (Category.assoc _ _ _).symm
      _ = ι₁ ≫ (h ≫ p ≫ Φ) ≫ (G.act (τ a)).left := congrArg (· ≫ _) hl2
  refine e1.trans (Eq.trans ?_ e2.symm)
  simp only [Category.assoc, hΦ]

end AlgebraicGeometry.Scheme.Etale.GaloisCovering

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

attribute [local instance] Functor.monObjObj

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k))) (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

-- Translation by an `n`-torsion point lies over multiplication by `n`.
theorem mulRight_left_comp_multiplication (a : A_[n]) :
    (GrpObj.mulRight (Additive.toMul a.1)).hom.left ≫
        ((A.baseChange (fieldMap k K)).multiplication n).left =
      ((A.baseChange (fieldMap k K)).multiplication n).left := by
  have h := mulRight_comp_multiplication K A n _ ((Submodule.mem_torsionBy_iff _ _).1 a.2)
  exact congrArg (fun f => Over.Hom.left f) h

-- Translation by a product is the composite of the translations.
theorem mulRight_mul_hom (a b : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) :
    (GrpObj.mulRight (a * b)).hom = (GrpObj.mulRight a).hom ≫ (GrpObj.mulRight b).hom := by
  simp only [GrpObj.mulRight_hom, ← Hom.mul_def]
  rw [comp_mul, comp_mul, Category.comp_id,
    ← Category.assoc, CartesianMonoidalCategory.toUnit_unique
      (_ ≫ CartesianMonoidalCategory.toUnit _) (CartesianMonoidalCategory.toUnit _),
    _root_.mul_assoc]

-- Translation by the unit is the identity.
theorem mulRight_one_hom :
    (GrpObj.mulRight (1 : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model)).hom =
      𝟙 _ := by
  rw [GrpObj.mulRight_hom, ← Hom.mul_def, comp_one, _root_.mul_one]

/-- The morphism `A_K × A_n(K) ⟶ A_K ×_{n, A_K, n} A_K`, `(y, a) ↦ (y, y + a)`, given on the copy
indexed by `a ∈ A_n(K)` by the identity and the translation `t_a`. -/
def translationPairing :
    (∐ fun _ : A_[n] ↦ (A.baseChange (fieldMap k K)).model.left) ⟶
      pullback ((A.baseChange (fieldMap k K)).multiplication n).left
        ((A.baseChange (fieldMap k K)).multiplication n).left :=
  Sigma.desc fun a ↦ pullback.lift (𝟙 _) (GrpObj.mulRight (Additive.toMul a.1)).hom.left
    ((Category.id_comp _).trans (mulRight_left_comp_multiplication K A n a).symm)

/-- **Multiplication by `n` is a Galois covering with group `A_n(K)`** (a hypothesis): `n_{A_K}`
is étale and surjective, and `A_n(K)`, acting by translations, makes it a Galois covering:
`(y, a) ↦ (y, y + a)` is an isomorphism `A_K × A_n(K) ≅ A_K ×_{n, A_K, n} A_K`. -/
structure MultiplicationGaloisCovering : Prop where
  etale : Etale ((A.baseChange (fieldMap k K)).multiplication n).left
  surjective : Surjective ((A.baseChange (fieldMap k K)).multiplication n).left
  isIso_translationPairing : IsIso (translationPairing K A n)

/-- Multiplication by `n` on `A_K`, as a Galois covering of `A_K` with group `A_n(K)` acting by
translations, under `MultiplicationGaloisCovering`. -/
def multiplicationGaloisCovering (H : MultiplicationGaloisCovering K A n) :
    Scheme.Etale.GaloisCovering (geometricFibre A.model K) A_[n] where
  P := @Scheme.Etale.mk (geometricFibre A.model K) _
    ((A.baseChange (fieldMap k K)).multiplication n).left H.etale
  act a := MorphismProperty.Over.homMk (GrpObj.mulRight (Additive.toMul a.1)).hom.left
    (mulRight_left_comp_multiplication K A n a)
  act_zero := by
    apply MorphismProperty.Over.Hom.ext
    have h := congrArg (fun f => Over.Hom.left f) (mulRight_one_hom K A)
    exact h
  act_add a b := by
    apply MorphismProperty.Over.Hom.ext
    have h := congrArg (fun f => Over.Hom.left f)
      (mulRight_mul_hom K A (Additive.toMul a.1) (Additive.toMul b.1))
    exact h
  surjective := H.surjective
  isIso_desc := H.isIso_translationPairing

/-- The group `A_n(K)` as a coefficient module of main's étale cohomology (`ULift`ed to its
universe). -/
abbrev torsionModule : ModuleCat.{1} Scalar :=
  ModuleCat.of Scalar (ULift.{1} A_[n])

/-- The action `s` of `σ ∈ Aut(K/k)` on the coefficient module `A_n(K)` (`galoisTorsionEquiv`). -/
def torsionModuleIso (σ : K ≃ₐ[k] K) : torsionModule K A n ≅ torsionModule K A n :=
  LinearEquiv.toModuleIso
    { toFun x := ULift.up (galoisTorsionEquiv K A σ n x.down)
      invFun x := ULift.up ((galoisTorsionEquiv K A σ n).symm x.down)
      left_inv x := congrArg ULift.up ((galoisTorsionEquiv K A σ n).symm_apply_apply x.down)
      right_inv x := congrArg ULift.up ((galoisTorsionEquiv K A σ n).apply_symm_apply x.down)
      map_add' x y := congrArg ULift.up (map_add (galoisTorsionEquiv K A σ n) x.down y.down)
      map_smul' r x := congrArg ULift.up (map_zsmul (galoisTorsionEquiv K A σ n) r.down x.down) }

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
