/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisConjugationTorsor
public import MathlibExt.AlgebraicGeometry.EtaleLocallyConstantPullback
public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstantNaturality

/-!
# Galois conjugation of the class of multiplication by `n`

Let `A` be an abelian scheme over a field `k`, `K/k` an extension, `σ ∈ Aut(K/k)` and
`α = id_A × Spec σ` the automorphism of the scheme `A_K` (`galoisSchemeIso`), and assume that
multiplication by `n` on `A_K` is a Galois covering with group `A_n(K)` acting by translations
(`MultiplicationGaloisCovering`).

* `multiplicationClass`: the class `c_n ∈ H¹(A_{K, et}, A_n(K))` of the `A_n(K)`-torsor `n_{A_K}`,
  in étale cohomology with coefficients in the constant sheaf `A_n(K)`.
* `galoisSchemeOperator_multiplicationClass`: **`α^*(c_n) = (s⁻¹)_*(c_n)`**, for the action `s` of
  `σ` on `A_n(K)`. This is the cohomological assertion of item 2 of the page on the Galois
  conjugation of the covering given by multiplication by `n`.

The proof follows the page. The morphism `θ : A_K ⟶ A_K ×_{n, A_K, α} A_K`, `y ↦ (α y, n y)`, is
an isomorphism over the second factor, and its inverse `θ⁻¹`, on points `p ↦ pr₁⁻¹ ≫ p ≫ α⁻¹`,
is a map from the pulled-back torsor to the torsor of `n_{A_K}` that is equivariant along the
identification of the coefficients followed by `s`, as `α⁻¹ ∘ t_a = t_{σa} ∘ α⁻¹`. The class of
the pulled-back torsor is the pullback of the class, and an equivariant map moves classes along
the map of coefficients. The sections of the pulled-back torsor are read through
`torsorPullbackSectionsEquiv`, with its action and restriction lemmas.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality (pushforward)

attribute [local instance] Functor.monObjObj

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k))) (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

section Theta

variable (σ : K ≃ₐ[k] K) (H : MultiplicationGaloisCovering K A n)

-- `α⁻¹` twists the translations: `α⁻¹ ∘ t_a = t_{σa} ∘ α⁻¹`.
private lemma act_comp_galoisSchemeOperator_inv (a : A_[n]) :
    ((multiplicationGaloisCovering K A n H).act a).left ≫ galoisSchemeOperator A.model K σ⁻¹ =
      galoisSchemeOperator A.model K σ⁻¹ ≫
        ((multiplicationGaloisCovering K A n H).act (galoisTorsionEquiv K A σ n a)).left := by
  have h := galoisSchemeOperator_comm_mulRight K A σ⁻¹
    (galoisConjugatePoint K A σ (Additive.toMul a.1))
  rw [galoisConjugatePoint_galoisConjugatePoint, inv_mul_cancel,
    galoisConjugatePoint_one_left] at h
  exact h

-- The morphism `θ⁻¹` on points: `p ↦ pr₁⁻¹ ≫ p ≫ α⁻¹`, from points of the covering over the base
-- change `U ×_{α⁻¹} A_K` to points of the covering over `U`.
private def thetaHom (U : (geometricFibre A.model K).Etale)
    (p : (MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        (galoisSchemeIso A.model K σ).inv).obj U ⟶
      (multiplicationGaloisCovering K A n H).P) :
    U ⟶ (multiplicationGaloisCovering K A n H).P :=
  MorphismProperty.Over.homMk
    (inv (pullback.fst U.hom (galoisSchemeIso A.model K σ).inv) ≫ p.left ≫
      galoisSchemeOperator A.model K σ⁻¹) (by
    have h1 : p.left ≫ ((A.baseChange (fieldMap k K)).multiplication n).left =
        pullback.snd U.hom (galoisSchemeIso A.model K σ).inv := MorphismProperty.Over.w p
    have hc := pullback.condition (f := U.hom) (g := (galoisSchemeIso A.model K σ).inv)
    have hn := galoisSchemeOperator_comm_multiplication K A σ⁻¹ n
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (p.left ≫ ·) hn).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ galoisSchemeOperator A.model K σ⁻¹) h1))))).trans
      ((congrArg (_ ≫ ·) hc.symm).trans (IsIso.inv_hom_id_assoc _ _))))

-- `θ⁻¹` is natural in `U`.
private lemma comp_thetaHom (U V : (geometricFibre A.model K).Etale) (g : V ⟶ U)
    (p : (MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        (galoisSchemeIso A.model K σ).inv).obj U ⟶
      (multiplicationGaloisCovering K A n H).P) :
    g ≫ thetaHom K A n σ H U p =
      thetaHom K A n σ H V ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0})
        ⊤ (galoisSchemeIso A.model K σ).inv).map g ≫ p) := by
  apply MorphismProperty.Over.Hom.ext
  have h : ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        (galoisSchemeIso A.model K σ).inv).map g).left ≫
      pullback.fst U.hom (galoisSchemeIso A.model K σ).inv =
      pullback.fst V.hom (galoisSchemeIso A.model K σ).inv ≫ g.left :=
    pullback.lift_fst _ _ _
  have h' : inv (pullback.fst V.hom (galoisSchemeIso A.model K σ).inv) ≫
      ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        (galoisSchemeIso A.model K σ).inv).map g).left =
      g.left ≫ inv (pullback.fst U.hom (galoisSchemeIso A.model K σ).inv) :=
    (IsIso.inv_comp_eq (pullback.fst V.hom (galoisSchemeIso A.model K σ).inv)).mpr
      (((IsIso.eq_comp_inv (pullback.fst U.hom (galoisSchemeIso A.model K σ).inv)).mpr h).trans
        (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h'.symm)).trans
    (Category.assoc _ _ _)

-- `θ⁻¹` as a morphism from the pulled-back torsor to the torsor of `n_{A_K}`, on sections through
-- `torsorPullbackSectionsEquiv`.
private def theta :
    (torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).P ⟶
      ((multiplicationGaloisCovering K A n H).torsor Scalar).P where
  hom :=
    { app U := ↾fun p ↦ ULift.up (thetaHom K A n σ H U.unop
        (ULift.down (torsorPullbackSectionsEquiv (galoisSchemeIso A.model K σ)
          ((multiplicationGaloisCovering K A n H).torsor Scalar) U p)))
      naturality U V f := by
        ext p
        have hm := torsorPullbackSectionsEquiv_map (galoisSchemeIso A.model K σ)
          ((multiplicationGaloisCovering K A n H).torsor Scalar) f p
        exact ULift.ext ((congrArg (fun q ↦ thetaHom K A n σ H V.unop (ULift.down q)) hm).trans
          (comp_thetaHom K A n σ H U.unop V.unop f.unop _).symm) }

-- `θ⁻¹` is equivariant along the identification of the coefficients followed by `s`.
private lemma theta_act (U : (geometricFibre A.model K).Etaleᵒᵖ)
    (p : (torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).P.obj.obj U)
    (m : ((pushforward (galoisSchemeIso A.model K σ).inv).obj
      (Scheme.Etale.locallyConstantModuleSheaf (geometricFibre A.model K) Scalar
        A_[n])).obj.obj U) :
    (theta K A n σ H).hom.app U ((torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).act U p m) =
      ((multiplicationGaloisCovering K A n H).torsor Scalar).act U
        ((theta K A n σ H).hom.app U p)
        ((((locallyConstantPushforwardIso (galoisSchemeIso A.model K σ)
          A_[n]).hom ≫
          Scheme.Etale.locallyConstantModuleSheafMap (geometricFibre A.model K)
            (torsionModuleIso K A n σ).hom).hom.app U).hom m) := by
  have hκ := locallyConstantPushforwardIso_hom_app (galoisSchemeIso A.model K σ)
    A_[n] U m
  have : IsIso (pullback.fst U.unop.hom (galoisSchemeIso A.model K σ).inv) := inferInstance
  let i := inv (pullback.fst U.unop.hom (galoisSchemeIso A.model K σ).inv)
  let q := torsorPullbackSectionsEquiv (galoisSchemeIso A.model K σ)
    ((multiplicationGaloisCovering K A n H).torsor Scalar) U p
  let m' := pushforwardSectionsEquiv (galoisSchemeIso A.model K σ) _ U m
  have key := (multiplicationGaloisCovering K A n H).comp_smulLeft_comp
    (T := (Scheme.Etale.forget _).obj ((MorphismProperty.Over.pullback
      (@Etale : MorphismProperty Scheme.{0}) ⊤ (galoisSchemeIso A.model K σ).inv).obj U.unop))
    (T' := (Scheme.Etale.forget _).obj U.unop) i (ULift.down q).left (ULift.down m')
    (galoisSchemeOperator A.model K σ⁻¹) (fun a ↦ galoisTorsionEquiv K A σ n a)
    (act_comp_galoisSchemeOperator_inv K A n σ H)
  have ha := torsorPullbackSectionsEquiv_act (galoisSchemeIso A.model K σ)
    ((multiplicationGaloisCovering K A n H).torsor Scalar) U p m
  apply ULift.ext
  refine (congrArg (fun q ↦ thetaHom K A n σ H U.unop (ULift.down q)) ha).trans ?_
  apply MorphismProperty.Over.Hom.ext
  refine key.trans ?_
  congr 1
  change _ = (((locallyConstantPushforwardIso (galoisSchemeIso A.model K σ)
    A_[n]).hom.hom.app U).hom m).down.map _
  rw [hκ]
  rfl

end Theta

variable [HasExt.{2} (Coefficients (geometricFibre A.model K))]

/-- **The class of multiplication by `n`.** Under `MultiplicationGaloisCovering`, the class
`c_n ∈ H¹(A_{K, et}, A_n(K))` of the `A_n(K)`-torsor `n_{A_K}` (`GaloisCovering.torsor`): its
torsor class (`SheafTorsor.torsorClass`, with the sign convention of `extClass`, as for
`kummerClass`), with coefficients the constant sheaf `A_n(K)` through
`constantSheafIsoLocallyConstantModule`. -/
@[expose]
def multiplicationClass (H : MultiplicationGaloisCovering K A n) :
    Abelian.Ext.{2} (constantUnit (geometricFibre A.model K))
      ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).obj
        (torsionModule K A n)) 1 :=
  (((multiplicationGaloisCovering K A n H).torsor Scalar).torsorClass).comp
    (Abelian.Ext.mk₀ (Scheme.Etale.constantSheafIsoLocallyConstantModule
      (geometricFibre A.model K) Scalar A_[n]).inv) (add_zero 1)

/-- **Galois conjugation of the covering given by multiplication by `n`:**
**`α^*(c_n) = (s⁻¹)_*(c_n)`.**
Let `A` be an abelian scheme over a field `k`, `K/k` an extension, `σ ∈ Aut(K/k)` and
`α = id_A × Spec σ`, and assume that multiplication by `n` on `A_K` is a Galois covering with group
`A_n(K)` acting by translations. Then the inverse image along `α` of its class `c_n`
(`constantCohomologyPullback`, through `α⁻¹ A_n(K) ≅ A_n(K)`) is `(s⁻¹)_*(c_n)`, for the action
`s` of `σ` on `A_n(K)`. -/
theorem galoisSchemeOperator_multiplicationClass (σ : K ≃ₐ[k] K)
    (H : MultiplicationGaloisCovering K A n) :
    constantCohomologyPullback (galoisSchemeIso A.model K σ).hom (torsionModule K A n) 1
        (multiplicationClass K A n H) =
      (multiplicationClass K A n H).comp (Abelian.Ext.mk₀
        ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
          (torsionModuleIso K A n σ).inv)) (zero_add 1) := by
  have hC := SheafTorsor.torsorClass_comp_mk₀ _ (theta K A n σ H) (theta_act K A n σ H)
  have hs : Scheme.Etale.locallyConstantModuleSheafMap (geometricFibre A.model K)
        (torsionModuleIso K A n σ).hom ≫
      Scheme.Etale.locallyConstantModuleSheafMap (geometricFibre A.model K)
        (torsionModuleIso K A n σ).inv = 𝟙 _ := by
    ext U s
    apply ULift.ext
    apply LocallyConstant.ext
    intro x
    exact congrArg ULift.down (congrArg (fun φ => φ.hom (ULift.up (s.down x)))
      (torsionModuleIso K A n σ).hom_inv_id)
  have hC' := congrArg (fun c => c.comp (Abelian.Ext.mk₀
    (Scheme.Etale.locallyConstantModuleSheafMap (geometricFibre A.model K)
      (torsionModuleIso K A n σ).inv)) (add_zero 1)) hC
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Category.assoc,
    hs, Category.comp_id] at hC'
  have hnat : Scheme.Etale.locallyConstantModuleSheafMap (geometricFibre A.model K)
        (torsionModuleIso K A n σ).inv ≫
      (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
        A_[n]).inv =
      (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
        A_[n]).inv ≫
        (constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
          (torsionModuleIso K A n σ).inv := by
    have h := Scheme.Etale.constantSheafIsoLocallyConstantModule_hom_naturality
      (geometricFibre A.model K) (torsionModuleIso K A n σ).inv
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  have hid : (EtaleCohomologyFunctoriality.pullback (galoisSchemeIso A.model K σ).hom).map
        (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
          A_[n]).inv ≫
      (constantSheafPullbackIso (galoisSchemeIso A.model K σ).hom).hom.app
        (torsionModule K A n) =
      (pullbackIsoPushforwardInv (galoisSchemeIso A.model K σ)).hom.app _ ≫
        (locallyConstantPushforwardIso (galoisSchemeIso A.model K σ) A_[n]).hom ≫
        (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
          A_[n]).inv := by
    have hn := (pullbackIsoPushforwardInv (galoisSchemeIso A.model K σ)).hom.naturality
      (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
        A_[n]).inv
    simp only [locallyConstantPushforwardIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rw [← Category.assoc ((pullbackIsoPushforwardInv _).hom.app _), ← hn, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  have step : (torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).torsorClass.comp
      (Abelian.Ext.mk₀ ((locallyConstantPushforwardIso (galoisSchemeIso A.model K σ)
        A_[n]).hom ≫
        (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
          A_[n]).inv)) (zero_add 1) =
      ((((multiplicationGaloisCovering K A n H).torsor Scalar).torsorClass).comp
        (Abelian.Ext.mk₀ (Scheme.Etale.constantSheafIsoLocallyConstantModule
          (geometricFibre A.model K) Scalar A_[n]).inv) (add_zero 1)).comp
        (Abelian.Ext.mk₀
          ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
            (torsionModuleIso K A n σ).inv)) (zero_add 1) := by
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_third_deg_zero, hC',
      Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hnat,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_third_deg_zero]
  unfold multiplicationClass
  rw [constantCohomologyPullback_eq]
  refine (cohomologyPullback_comp_mk₀ (galoisSchemeIso A.model K σ).hom _ _ _).trans ?_
  rw [hid]
  refine (cohomologyPullback_comp (galoisSchemeIso A.model K σ).hom _ _ _).trans ?_
  erw [← torsorClass_torsorPullback]
  exact step

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
