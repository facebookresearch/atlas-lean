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
import all MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
import all MathlibExt.AlgebraicGeometry.EtaleTorsorPullback
import all MathlibExt.AlgebraicGeometry.EtaleLocallyConstantPullback

/-!
# Galois conjugation of the class of multiplication by `n`

Let `A` be an abelian scheme over a field `k`, `K/k` an extension, `σ ∈ Aut(K/k)` and
`α = id_A × Spec σ` the automorphism of the scheme `A_K` (`galoisSchemeIso`), and assume that
multiplication by `n` on `A_K` is a Galois covering with group `A_n(K)` acting by translations
(`MultiplicationGaloisCovering`).

* `multiplicationClass`: the class `c_n ∈ H¹(A_{K, et}, A_n(K))` of the `A_n(K)`-torsor `n_{A_K}`,
  in main's étale cohomology with coefficients in the constant sheaf `A_n(K)`.
* `galoisSchemeOperator_multiplicationClass`: **`α^*(c_n) = (s⁻¹)_*(c_n)`**, for the action `s` of
  `σ` on `A_n(K)`. This is item 2 of the page on the Galois conjugation of the covering given by
  multiplication by `n`.

The proof follows the page. The morphism `θ : A_K ⟶ A_K ×_{n, A_K, α} A_K`, `y ↦ (α y, n y)`, is
an isomorphism over the second factor, and its inverse `θ⁻¹`, on points `p ↦ pr₁⁻¹ ≫ p ≫ α⁻¹`,
is a map from the pulled-back torsor to the torsor of `n_{A_K}` that is equivariant along the
identification of the coefficients followed by `s`, as `t_a ∘ α⁻¹ = α⁻¹ ∘ t_{σa}`. The class of
the pulled-back torsor is the pullback of the class, and an equivariant map moves classes along
the map of coefficients.

The private helpers reach the sections of the direct image and of the pulled-back torsor, and the
definitions of the pullback on cohomology and of the identification of locally constant sheaves,
with `import all`: these are not exposed, and the base change functor of
`EtaleCohomologyFunctoriality` is private. They are to be re-checked when that module switches to
the base change of the open pull requests #12678/#12713.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

attribute [local instance] Functor.monObjObj

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k))) (n : ℤ)

section Theta

variable (σ : K ≃ₐ[k] K) (H : MultiplicationGaloisCovering K A n)

-- `α⁻¹` twists the translations: `t_a ∘ α⁻¹ = α⁻¹ ∘ t_{σa}`.
private lemma act_comp_galoisSchemeOperator_inv (a : torsionPoints K A n) :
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
    (p : (baseChange (galoisSchemeIso A.model K σ).inv).obj U ⟶
      (multiplicationGaloisCovering K A n H).P) :
    U ⟶ (multiplicationGaloisCovering K A n H).P :=
  MorphismProperty.Over.homMk
    (inv (pullback.fst U.hom (galoisSchemeIso A.model K σ).inv) ≫ p.left ≫
      galoisSchemeOperator A.model K σ⁻¹) (by
    have h1 : p.left ≫ ((A.baseChange (fieldMap k K)).multiplication n).left =
        pullback.snd U.hom (galoisSchemeIso A.model K σ).inv := Scheme.Etale.left_comp_hom p
    have hc := pullback.condition (f := U.hom) (g := (galoisSchemeIso A.model K σ).inv)
    have hn := galoisSchemeOperator_comm_multiplication K A σ⁻¹ n
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (p.left ≫ ·) hn).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ galoisSchemeOperator A.model K σ⁻¹) h1))))).trans
      ((congrArg (_ ≫ ·) hc.symm).trans (IsIso.inv_hom_id_assoc _ _))))

-- `θ⁻¹` is natural in `U`.
private lemma comp_thetaHom (U V : (geometricFibre A.model K).Etale) (g : V ⟶ U)
    (p : (baseChange (galoisSchemeIso A.model K σ).inv).obj U ⟶
      (multiplicationGaloisCovering K A n H).P) :
    g ≫ thetaHom K A n σ H U p =
      thetaHom K A n σ H V ((baseChange (galoisSchemeIso A.model K σ).inv).map g ≫ p) := by
  apply MorphismProperty.Over.Hom.ext
  have h : ((baseChange (galoisSchemeIso A.model K σ).inv).map g).left ≫
      pullback.fst U.hom (galoisSchemeIso A.model K σ).inv =
      pullback.fst V.hom (galoisSchemeIso A.model K σ).inv ≫ g.left :=
    pullback.lift_fst _ _ _
  have h' : inv (pullback.fst V.hom (galoisSchemeIso A.model K σ).inv) ≫
      ((baseChange (galoisSchemeIso A.model K σ).inv).map g).left =
      g.left ≫ inv (pullback.fst U.hom (galoisSchemeIso A.model K σ).inv) :=
    (IsIso.inv_comp_eq (pullback.fst V.hom (galoisSchemeIso A.model K σ).inv)).mpr
      (((IsIso.eq_comp_inv (pullback.fst U.hom (galoisSchemeIso A.model K σ).inv)).mpr h).trans
        (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h'.symm)).trans
    (Category.assoc _ _ _)

-- `θ⁻¹` as a morphism from the pulled-back torsor to the torsor of `n_{A_K}`.
private def theta :
    (torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).P ⟶
      ((multiplicationGaloisCovering K A n H).torsor Scalar).P where
  hom :=
    { app U := ↾fun p ↦ ULift.up (thetaHom K A n σ H U.unop p.down)
      naturality U V f := by
        ext p
        exact ULift.ext (comp_thetaHom K A n σ H U.unop V.unop f.unop p.down).symm }

-- `θ⁻¹` is equivariant along the identification of the coefficients followed by `s`.
private lemma theta_act (U : (geometricFibre A.model K).Etaleᵒᵖ)
    (p : (torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).P.obj.obj U)
    (m : ((pushforward (galoisSchemeIso A.model K σ).inv).obj
      (Scheme.Etale.locallyConstantModuleSheaf (geometricFibre A.model K) Scalar
        (torsionPoints K A n))).obj.obj U) :
    (theta K A n σ H).hom.app U ((torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).act U p m) =
      ((multiplicationGaloisCovering K A n H).torsor Scalar).act U
        ((theta K A n σ H).hom.app U p)
        ((((locallyConstantPushforwardIso (galoisSchemeIso A.model K σ)
          (torsionPoints K A n)).hom ≫
          Scheme.Etale.locallyConstantModuleSheafMap (geometricFibre A.model K)
            (torsionModuleIso K A n σ).hom).hom.app U).hom m) := by
  have hκ := locallyConstantPushforwardIso_hom_app (galoisSchemeIso A.model K σ)
    (torsionPoints K A n) U m
  have : IsIso (pullback.fst U.unop.hom (galoisSchemeIso A.model K σ).inv) := inferInstance
  let i := inv (pullback.fst U.unop.hom (galoisSchemeIso A.model K σ).inv)
  have key := (multiplicationGaloisCovering K A n H).comp_smulLeft_comp
    (T := (Scheme.Etale.forget _).obj ((baseChange (galoisSchemeIso A.model K σ).inv).obj U.unop))
    (T' := (Scheme.Etale.forget _).obj U.unop) i
    (show ULift (_ ⟶ _) from p).down.left (show ULift (LocallyConstant _ _) from m).down
    (galoisSchemeOperator A.model K σ⁻¹) (fun a ↦ galoisTorsionEquiv K A σ n a)
    (act_comp_galoisSchemeOperator_inv K A n σ H)
  apply ULift.ext
  apply MorphismProperty.Over.Hom.ext
  refine key.trans ?_
  congr 1
  change _ = (((locallyConstantPushforwardIso (galoisSchemeIso A.model K σ)
    (torsionPoints K A n)).hom.hom.app U).hom m).down.map _
  rw [hκ]
  rfl

end Theta

variable [HasExt.{2} (Coefficients (geometricFibre A.model K))]

/-- **The class of multiplication by `n`.** Under `MultiplicationGaloisCovering`, the class
`c_n ∈ H¹(A_{K, et}, A_n(K))` of the `A_n(K)`-torsor `n_{A_K}` (`GaloisCovering.torsor`): its
torsor class (`SheafTorsor.torsorClass`, with the sign convention of `extClass`, as main's
`kummerClass`), with coefficients the constant sheaf `A_n(K)` through
`constantSheafIsoLocallyConstantModule`. -/
def multiplicationClass (H : MultiplicationGaloisCovering K A n) :
    Abelian.Ext.{2} (constantUnit (geometricFibre A.model K))
      ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).obj
        (torsionModule K A n)) 1 :=
  (((multiplicationGaloisCovering K A n H).torsor Scalar).torsorClass).comp
    (Abelian.Ext.mk₀ (Scheme.Etale.constantSheafIsoLocallyConstantModule
      (geometricFibre A.model K) Scalar (torsionPoints K A n)).inv) (add_zero 1)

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
        (torsionPoints K A n)).inv =
      (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
        (torsionPoints K A n)).inv ≫
        (constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
          (torsionModuleIso K A n σ).inv := by
    have h := Scheme.Etale.constantSheafIsoLocallyConstantModule_hom_naturality
      (geometricFibre A.model K) (torsionModuleIso K A n σ).inv
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  have hid : (EtaleCohomologyFunctoriality.pullback (galoisSchemeIso A.model K σ).hom).map
        (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
          (torsionPoints K A n)).inv ≫
      (constantSheafPullbackIso (galoisSchemeIso A.model K σ).hom).hom.app
        (torsionModule K A n) =
      (pullbackIsoPushforwardInv (galoisSchemeIso A.model K σ)).hom.app _ ≫
        (locallyConstantPushforwardIso (galoisSchemeIso A.model K σ) (torsionPoints K A n)).hom ≫
        (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
          (torsionPoints K A n)).inv := by
    have hn := (pullbackIsoPushforwardInv (galoisSchemeIso A.model K σ)).hom.naturality
      (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
        (torsionPoints K A n)).inv
    simp only [locallyConstantPushforwardIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Iso.app_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc ((pullbackIsoPushforwardInv _).hom.app _), ← hn, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  have step : (torsorPullback (galoisSchemeIso A.model K σ)
      ((multiplicationGaloisCovering K A n H).torsor Scalar)).torsorClass.comp
      (Abelian.Ext.mk₀ ((locallyConstantPushforwardIso (galoisSchemeIso A.model K σ)
        (torsionPoints K A n)).hom ≫
        (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
          (torsionPoints K A n)).inv)) (zero_add 1) =
      ((((multiplicationGaloisCovering K A n H).torsor Scalar).torsorClass).comp
        (Abelian.Ext.mk₀ (Scheme.Etale.constantSheafIsoLocallyConstantModule
          (geometricFibre A.model K) Scalar (torsionPoints K A n)).inv) (add_zero 1)).comp
        (Abelian.Ext.mk₀
          ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
            (torsionModuleIso K A n σ).inv)) (zero_add 1) := by
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_third_deg_zero, hC',
      Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hnat,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_third_deg_zero]
  unfold multiplicationClass constantCohomologyPullback
  refine (cohomologyPullback_comp_mk₀ (galoisSchemeIso A.model K σ).hom _ _ _).trans ?_
  rw [hid]
  refine (cohomologyPullback_comp (galoisSchemeIso A.model K σ).hom _ _ _).trans ?_
  erw [← torsorClass_torsorPullback]
  exact step

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
