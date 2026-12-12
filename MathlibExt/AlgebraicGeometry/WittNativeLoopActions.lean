/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittLoopQuotientActions
public import MathlibExt.AlgebraicGeometry.WittLoopSheafAction
public import MathlibExt.AlgebraicGeometry.WittLoopCoefficientEqualizers
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import MathlibExt.CategoryTheory.Sites.CommAlgHomDescent
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The loop group action on the fpqc Witt Grassmannian

For an affine group, sections over a test ring are maps from its coordinate algebra. They satisfy
descent because the integral and localized ramified Witt coefficient rings preserve finite products
and the equalizer of a faithfully flat family. Left multiplication on loop classes then extends
over the sheafification of the quotient.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.WittQuotientActions

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.WittQuotientActionModels
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests

private def ringDiagram {C : Type 1} [Category.{0} C] (B : Type) [CommRing B]
    (D : C → Type) [∀ c, CommRing (D c)] (scalar : ∀ c, B →+* D c)
    (m : ∀ {c d}, (c ⟶ d) → D c →+* D d)
    (hs : ∀ {c d} (f : c ⟶ d) b, m f (scalar c b) = scalar d b)
    (hi : ∀ c, m (𝟙 c) = RingHom.id _)
    (hc : ∀ {c d t} (f : c ⟶ d) (g : d ⟶ t), m (f ≫ g) = (m g).comp (m f)) :
    C ⥤ CommAlgCat B := by
  letI (c : C) : Algebra B (D c) := (scalar c).toAlgebra
  exact
    { obj c := CommAlgCat.of B (D c)
      map f := CommAlgCat.ofHom { __ := m f, commutes' := hs f }
      map_id c := CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun (hi c)))
      map_comp f g := CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun (hc f g))) }

private theorem affinePointsSheaf {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (B : Type) [CommRing B] (F : Cᵒᵖ ⥤ CommAlgCat B)
    (hF : Presieve.IsSheaf J (F ⋙ forget (CommAlgCat B)))
    (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom] :
    Presheaf.IsSheaf J (F ⋙ (algSpec (.of B)).rightOp ⋙ yonedaGrpObj G ⋙
      GrpCat.uliftFunctor.{1, 0}) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget GrpCat.{1}), isSheaf_iff_isSheaf_of_type]
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  let t := Spec.fullyFaithful.preimage (G.left.isoSpec.inv ≫ G.hom)
  let _ : Algebra B Γ(G.left, ⊤) := t.unop.hom.toAlgebra
  let A := CommAlgCat.of B Γ(G.left, ⊤)
  let e : G ≅ (algSpec (.of B)).obj (op A) := Over.isoMk G.left.isoSpec (by
    change G.left.isoSpec.hom ≫ Scheme.Spec.map t = G.hom
    rw [Spec.fullyFaithful.map_preimage, Iso.hom_inv_id_assoc])
  let P := F ⋙ coyoneda.obj (op A)
  have hP : Presieve.IsSheaf J P := fun _ s hs ↦ commAlgHomPresheaf_isSheafFor A F _ (hF s hs)
  let equiv (X : C) : (A ⟶ F.obj (op X)) ≃ ULift.{1}
      ((algSpec (.of B)).obj (op (F.obj (op X))) ⟶ G) :=
    let o : (A ⟶ F.obj (op X)) ≃ (op (F.obj (op X)) ⟶ op A) := ⟨(·.op), (·.unop),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    (o.trans (algSpec.fullyFaithful (R := .of B)).homEquiv).trans <|
      ((Iso.refl _).homCongr e.symm).trans Equiv.ulift.symm
  apply Presieve.isSheaf_of_nat_equiv (P₁ := P)
    (P₂ := (F ⋙ (algSpec (.of B)).rightOp ⋙ yonedaGrpObj G ⋙ GrpCat.uliftFunctor.{1, 0}) ⋙
      forget GrpCat.{1}) (fun {X} ↦ equiv X) _ hP
  intro X Y f g
  apply ULift.ext
  change 𝟙 _ ≫ (algSpec (.of B)).map ((g ≫ F.map f.op).op) ≫ e.inv =
    (algSpec (.of B)).map (F.map f.op).op ≫ 𝟙 _ ≫ (algSpec (.of B)).map g.op ≫ e.inv
  simp [Category.assoc]

variable (p : ℕ) [Fact p.Prime] (k B : Type) [CommRing k] [CommRing B]
  [Algebra (WittVector p k) B] (pi : B)

private def integralDiagram := ringDiagram B (Integral p k B) (coefficient p k B)
  (integralMap p k B) (integralMap_coefficient p k B) (integralMap_id p k B)
  (integralMap_comp p k B)

private def rationalDiagram := ringDiagram B (Rational p k B pi)
  (fun R ↦ (algebraMap _ _).comp (coefficient p k B R)) (rationalMap p k B pi)
  (fun {R S} f b ↦ by simp only [RingHom.comp_apply, rationalMap_unit, integralMap_coefficient])
  (rationalMap_id p k B pi) (rationalMap_comp p k B pi)

private theorem positiveGroupDescent [Module.Flat (WittVector p k) B]
    (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom] : PositiveDescent p k B G := by
  let F := (opOpEquivalence (PerfectAlgebra p k)).functor ⋙ integralDiagram p k B
  have h := fpqcSheaf_of_products_equalizers (integralDiagram p k B ⋙ forget (CommAlgCat B))
    (fun _ _ S ↦ integralMap_product B S) (fun f i j ↦ integralMap_equalizer B f i j)
  exact affinePointsSheaf (fpqcTopology p k) B F h G

private theorem fullGroupDescent [Module.Flat (WittVector p k) B]
    (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom] : LoopDescent p k B pi G := by
  let F := (opOpEquivalence (PerfectAlgebra p k)).functor ⋙ rationalDiagram p k B pi
  have h := fpqcSheaf_of_products_equalizers (rationalDiagram p k B pi ⋙ forget (CommAlgCat B))
    (fun _ _ S ↦ rationalMap_product B pi S) (fun f i j ↦ rationalMap_equalizer B pi f i j)
  exact affinePointsSheaf (fpqcTopology p k) B F h G

-- Per docs/contributing/reviewing.md, `_fp`, `_sm`, `_gc` name formerly anonymous unused instances.
/-- **The loop group action on the Witt vector affine Grassmannian.** Let $p$ be a prime, $k$ a
perfect field of characteristic $p$, $B$ a complete discrete valuation ring, finite and totally
ramified over $W(k)$, with uniformizer π and residue field $k$ (`CoefficientData`), and $G$ an
affine smooth group scheme over $B$ with geometrically connected fibres. Then the loop group $LG$
acts on the left on the quotient presheaf $LG/L^+G$ by multiplication of representatives; $LG$ and
the positive loop group $L^+G$ are fpqc sheaves on perfect $k$-algebras; and the sheaf $LG$ acts on
the fpqc Grassmannian sheaf, compatibly with its action on the quotient presheaf (`QuotientActions`;
Zhu, arXiv:1407.8519, Sections 1.1–1.2). -/
public def nativeLoopQuotientActions
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
    (C : CoefficientData p k B pi)
    (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom]
    -- Descent does not use local finite presentation, smoothness, or geometric connectedness.
    [_fp : LocallyOfFinitePresentation G.hom] [_sm : Smooth G.hom]
    [_gc : GeometricallyConnected G.hom] : QuotientActions p k B pi G := by
  have := C.flat
  let H := fullGroupDescent p k B pi G
  let A := rawLeftMultiplication p k B pi G
  exact ⟨A, H, positiveGroupDescent p k B G, sheafifyLeftMultiplication p k B pi G H A⟩

end WantedExt.AlgebraicGeometry.WittQuotientActions
