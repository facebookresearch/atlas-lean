/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado

module

public import MathlibExt.CategoryTheory.Sites.Point.SkyscraperGerms
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageStalks

/-!
# Germ coordinates of small étale inverse image

Let f : X → Y be a morphism of schemes in universe u, Ω a separably
closed field in universe u, and x : Spec Ω → X. Coefficients are abelian
groups in c = max(u, w). Base change identifies geometric lifts
fiber_x(U ×_Y X) ≅ fiber_(f∘x)(U) for each étale Y-scheme U.

On skyscraper sections, the inverse right-adjoint comparison evaluates
at the inverse base-change coordinate. The inverse stalk comparison
Q_(f∘x) → (f*Q)_x sends the germ represented by (U, z, a) to the germ
of the inverse-image unit applied to a over U ×_Y X, at the coordinate
corresponding to z. This describes the same inverse-image adjunction
and stalk isomorphism on section representatives.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false


section

universe u w vC uC uA vA p
open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.DerivedSections

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]


/-- Let f : X → Y be a morphism of schemes in universe u,
Ω a separably closed field in universe u, x : Spec Ω → X a geometric
point, and c = max(u, w). For U ∈ Etale(Y), let
σ_U : fiber_x(U ×_Y X) ≅ fiber_(f∘x)(U) be the base-change point comparison.
For M ∈ AddCommGrpCat c, the inverse comparison
f_*(Skyscraper_x M) → Skyscraper_(f∘x) M has section value
s ↦ (z ↦ s(σ_U⁻¹(z))) over U.
Equivalently, evaluating its output at z is evaluation of the input
at σ_U⁻¹(z). -/
theorem smallEtaleInverseImageCommonGeometricStalkRightIso_inv_app_π
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (M : AddCommGrpCat.{max u w}) (U : Y.Etale)
    (z : (smallEtaleGeometricPointCommon.{u, w} (x ≫ f)).fiber.obj U) :
    ((smallEtaleInverseImageCommonGeometricStalkRightIso.{u, w} f x).inv.app M).hom.app
          (op U) ≫
        Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} (x ≫ f)).fiber.obj U) => M) z =
      Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} x).fiber.obj
          ((smallEtaleBaseChange f).obj U)) => M)
        ((smallEtaleBaseChangeCommonPointFiberIso.{u, w} f x).inv.app U z) := by
  let Φ := smallEtaleGeometricPointCommon.{u, w} x
  let Ψ := smallEtaleGeometricPointCommon.{u, w} (x ≫ f)
  let β := smallEtaleBaseChangeCommonPointFiberIso.{u, w} f x
  let ρ := smallEtaleInverseImageCommonGeometricStalkRightIso.{u, w} f x
  let S : AddCommGrpCat.{max u w} := (Ψ.skyscraperSheafFunctor.obj M).obj.obj (op U)
  let T : AddCommGrpCat.{max u w} :=
    ((Φ.skyscraperSheafFunctor ⋙ smallEtaleDirectImage.{u, max u w} f).obj M).obj.obj (op U)
  let r : S ⟶ T := (ρ.hom.app M).hom.app (op U)
  let i : T ⟶ S := (ρ.inv.app M).hom.app (op U)
  let π : S ⟶ M := Pi.π (fun (_ : Ψ.fiber.obj U) => M) z
  let q : T ⟶ M := Pi.π (fun (_ : Φ.fiber.obj ((smallEtaleBaseChange f).obj U)) => M)
    (β.inv.app U z)
  have hz : β.hom.app U (β.inv.app U z) = z := by
    have h := ConcreteCategory.congr_hom (β.inv_hom_id_app U) z
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h
  have hr : r ≫ q = π := by
    have h := smallEtaleInverseImageCommonGeometricStalkRightIso_hom_app_π.{u, w}
      f x M U (β.inv.app U z)
    change r ≫ q = Pi.π (fun (_ : Ψ.fiber.obj U) => M)
      (β.hom.app U (β.inv.app U z)) at h
    exact h.trans (congrArg (fun t => Pi.π (fun (_ : Ψ.fiber.obj U) => M) t) hz)
  have hi : i ≫ r = 𝟙 T := by
    have h := congrArg (fun t =>
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}).map t)
      (ρ.inv_hom_id_app M)
    have hU := NatTrans.congr_app h (op U)
    simp only [Functor.map_comp, Functor.map_id, NatTrans.comp_app, NatTrans.id_app] at hU
    exact hU
  change i ≫ π = q
  exact (congrArg (fun t => i ≫ t) hr.symm).trans
    ((Category.assoc i r q).symm.trans
      ((congrArg (fun t => t ≫ q) hi).trans (Category.id_comp q)))


/-- Let f : X → Y be a morphism of schemes in universe u,
Ω a separably closed field in universe u, x : Spec Ω → X a geometric
point, and c = max(u, w). For U ∈ Etale(Y), let
σ_U : fiber_x(U ×_Y X) ≅ fiber_(f∘x)(U) be the base-change point comparison.
For an AddCommGrpCat c-valued étale sheaf Q on Y, the inverse
stalk comparison Q_(f∘x) → (f*Q)_x sends the germ of a ∈ Q(U)
at z ∈ fiber_(f∘x)(U) to the germ of η_Q,U(a) over U ×_Y X
at σ_U⁻¹(z). Here η : Q → f_*f*Q is the inverse-image adjunction unit. -/
theorem smallEtaleInverseImageCommonGeometricStalkIso_inv_original_germ
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (Q : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (U : Y.Etale)
    (z : (smallEtaleGeometricPointCommon.{u, w} (x ≫ f)).fiber.obj U) :
    (smallEtaleGeometricPointCommon.{u, w} (x ≫ f)).toPresheafFiber U z Q.obj ≫
        (smallEtaleInverseImageCommonGeometricStalkIso.{u, w} f x).inv.app Q =
      ((smallEtaleInverseImageAdjunction.{u, w} f).unit.app Q).hom.app (op U) ≫
        (smallEtaleGeometricPointCommon.{u, w} x).toPresheafFiber
          ((smallEtaleBaseChange f).obj U)
          ((smallEtaleBaseChangeCommonPointFiberIso.{u, w} f x).inv.app U z)
          ((smallEtaleInverseImage.{u, w} f).obj Q).obj := by
  let Φ := smallEtaleGeometricPointCommon.{u, w} x
  let I := smallEtaleGeometricPointCommon.{u, w} (x ≫ f)
  let L := smallEtaleInverseImage.{u, w} f
  let D := smallEtaleDirectImage.{u, max u w} f
  let af : L ⊣ D := smallEtaleInverseImageAdjunction.{u, w} f
  let a := I.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let b := af.comp (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w}))
  let κ := smallEtaleInverseImageCommonGeometricStalkIso.{u, w} f x
  let ρ := smallEtaleInverseImageCommonGeometricStalkRightIso.{u, w} f x
  let M : AddCommGrpCat.{max u w} := Φ.sheafFiber.obj (L.obj Q)
  let zT : Φ.fiber.obj ((smallEtaleBaseChange f).obj U) :=
    (smallEtaleBaseChangeCommonPointFiberIso.{u, w} f x).inv.app U z
  have hk : (conjugateEquiv b a).symm ρ.inv = κ.inv := by
    change (conjugateEquiv b a).symm (conjugateEquiv b a κ.inv) = κ.inv
    exact (conjugateEquiv b a).symm_apply_apply κ.inv
  have hu := unit_conjugateEquiv_symm b a ρ.inv Q
  rw [hk] at hu
  have hL : ((b.unit.app Q) ≫ ρ.inv.app M).hom.app (op U) ≫
      Pi.π (fun (_ : I.fiber.obj U) => M) z =
      (af.unit.app Q).hom.app (op U) ≫
        Φ.toPresheafFiber ((smallEtaleBaseChange f).obj U) zT (L.obj Q).obj := by
    let u := (af.unit.app Q).hom.app (op U)
    let v := (Φ.skyscraperSheafAdjunction.unit.app (L.obj Q)).hom.app
      (op ((smallEtaleBaseChange f).obj U))
    let π := Pi.π (fun (_ : I.fiber.obj U) => M) z
    let q := Pi.π (fun (_ : Φ.fiber.obj ((smallEtaleBaseChange f).obj U)) => M) zT
    let r := (ρ.inv.app M).hom.app (op U)
    have hη : (b.unit.app Q).hom.app (op U) = u ≫ v := by
      have h := congrArg (fun t => t.hom.app (op U))
        (Adjunction.comp_unit_app af Φ.skyscraperSheafAdjunction Q)
      simpa only [NatTrans.comp_app, smallEtaleDirectImage_map_app] using h
    have hρ : r ≫ π = q :=
      smallEtaleInverseImageCommonGeometricStalkRightIso_inv_app_π.{u, w} f x M U z
    have hq : v ≫ q = Φ.toPresheafFiber ((smallEtaleBaseChange f).obj U) zT (L.obj Q).obj :=
      Φ.skyscraperSheafAdjunction_unit_app_π (L.obj Q) ((smallEtaleBaseChange f).obj U) zT
    change ((b.unit.app Q).hom.app (op U) ≫ r) ≫ π =
      u ≫ Φ.toPresheafFiber ((smallEtaleBaseChange f).obj U) zT (L.obj Q).obj
    exact (Category.assoc _ r π).trans
      ((congrArg (fun t => (b.unit.app Q).hom.app (op U) ≫ t) hρ).trans
        ((congrArg (fun t => t ≫ q) hη).trans
          ((Category.assoc u v q).trans (congrArg (fun t => u ≫ t) hq))))
  have hR : ((a.unit.app Q) ≫ I.skyscraperSheafFunctor.map (κ.inv.app Q)).hom.app
      (op U) ≫ Pi.π (fun (_ : I.fiber.obj U) => M) z =
      I.toPresheafFiber U z Q.obj ≫ κ.inv.app Q := by
    let u := (a.unit.app Q).hom.app (op U)
    let t := κ.inv.app Q
    let π := Pi.π (fun (_ : I.fiber.obj U) => M) z
    let q := Pi.π (fun (_ : I.fiber.obj U) => I.sheafFiber.obj Q) z
    have hp : Limits.Pi.map (fun (_ : I.fiber.obj U) => t) ≫ π = q ≫ t :=
      Limits.Pi.map_π (fun (_ : I.fiber.obj U) => t) z
    have hq : u ≫ q = I.toPresheafFiber U z Q.obj :=
      I.skyscraperSheafAdjunction_unit_app_π Q U z
    change (u ≫ Limits.Pi.map (fun (_ : I.fiber.obj U) => t)) ≫ π =
      I.toPresheafFiber U z Q.obj ≫ t
    exact (Category.assoc u _ π).trans
      ((congrArg (fun r => u ≫ r) hp).trans
        ((Category.assoc u q t).symm.trans (congrArg (fun r => r ≫ t) hq)))
  have hv := congrArg (fun t => t.hom.app (op U) ≫
    Pi.π (fun (_ : I.fiber.obj U) => M) z) hu
  exact hR.symm.trans (hv.symm.trans hL)

end AlgebraicGeometry.Scheme.DerivedSections

end
