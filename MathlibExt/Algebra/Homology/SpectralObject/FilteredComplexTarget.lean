/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.Functor
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact target transport of monomorphic cochain diagrams

An exact additive functor compares every interval quotient of a cochain diagram
with the quotient of the mapped diagram. The canonical homology comparisons
retain interval maps and their original connecting morphisms. These maps give
an isomorphism of the whole quotient spectral objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex

universe uD vD uE vE uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} [Category.{vI} I]
  (F : I ⥤ CochainComplex D ℤ) (H : D ⥤ E) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation "HC" => H.mapHomologicalComplex (.up ℤ)
local notation "G" => F ⋙ HC

/-- The mapped original interval quotient is the quotient of the mapped diagram. -/
def intervalQuotientTargetIso : intervalQuotientFunctor F ⋙ HC ≅ intervalQuotientFunctor G :=
  NatIso.ofComponents (fun S => PreservesCokernel.iso HC (F.map S.hom))
    (fun {S T} φ => by
      have h : F.map S.hom ≫ F.map (φ.app 1) = F.map (φ.app 0) ≫ F.map T.hom :=
        (F.map_comp _ _).symm.trans
          ((F.congr_map (ComposableArrows.naturality' φ 0 1)).trans (F.map_comp _ _))
      simpa only [intervalQuotientFunctor, Functor.comp_map] using
        (preserves_cokernel_iso_comp_cokernel_map (G := HC) (f := F.map S.hom)
          (F.map T.hom) (F.map (φ.app 0)) (F.map (φ.app 1)) h).symm)

/-- The target interval comparison retains the original upper-endpoint quotient projection. -/
@[reassoc]
theorem intervalQuotientTargetIso_π (S : ComposableArrows I 1) :
    HC.map (cokernel.π (F.map S.hom)) ≫ (intervalQuotientTargetIso F H).hom.app S =
      cokernel.π (G.map S.hom) :=
  PreservesCokernel.π_iso_hom HC (F.map S.hom)

/-- Exact target transport compares the cohomology of every interval. -/
def intervalHomologyTargetIso (n : ℤ) :
    (intervalQuotientFunctor F ⋙ homologyFunctor D (.up ℤ) n) ⋙ H ≅
      intervalQuotientFunctor G ⋙ homologyFunctor E (.up ℤ) n :=
  Functor.associator (intervalQuotientFunctor F) (homologyFunctor D (.up ℤ) n) H ≪≫
    isoWhiskerLeft (intervalQuotientFunctor F) (mapHomologyFunctorIso n H).symm ≪≫
      (Functor.associator (intervalQuotientFunctor F) HC (homologyFunctor E (.up ℤ) n)).symm ≪≫
        isoWhiskerRight (intervalQuotientTargetIso F H) (homologyFunctor E (.up ℤ) n)

/-- The interval homology comparison is the canonical preserved-homology map
followed by the quotient comparison. -/
@[simp]
theorem intervalHomologyTargetIso_hom_app (n : ℤ) (S : ComposableArrows I 1) :
    ((intervalHomologyTargetIso F H n).app S).hom =
      (((cokernel (F.map S.hom)).sc n).mapHomologyIso H).inv ≫
        homologyMap ((intervalQuotientTargetIso F H).hom.app S) n := by
  change (𝟙 _ ≫ ((((cokernel (F.map S.hom)).sc n).mapHomologyIso H).inv ≫
    (𝟙 _ ≫ homologyMap ((intervalQuotientTargetIso F H).hom.app S) n))) = _
  simp only [Category.id_comp]

/-- All three original interval quotients are mapped through the same comparison. -/
def intervalQuotientTargetSequenceMap (S : ComposableArrows I 2) :
    (intervalQuotientSequence F S).map HC ⟶ intervalQuotientSequence G S where
  τ₁ := (intervalQuotientTargetIso F H).hom.app ((functorArrows I 0 1 2).obj S)
  τ₂ := (intervalQuotientTargetIso F H).hom.app ((functorArrows I 0 2 2).obj S)
  τ₃ := (intervalQuotientTargetIso F H).hom.app ((functorArrows I 1 2 2).obj S)
  comm₁₂ := by
    change (intervalQuotientTargetIso F H).hom.app ((functorArrows I 0 1 2).obj S) ≫
        (intervalQuotientSequence G S).f =
      HC.map (intervalQuotientSequence F S).f ≫
        (intervalQuotientTargetIso F H).hom.app ((functorArrows I 0 2 2).obj S)
    rw [← intervalQuotientSequence_f F S, ← intervalQuotientSequence_f G S]
    exact ((intervalQuotientTargetIso F H).hom.naturality
      ((mapFunctorArrows I 0 1 0 2 2).app S)).symm
  comm₂₃ := by
    change (intervalQuotientTargetIso F H).hom.app ((functorArrows I 0 2 2).obj S) ≫
        (intervalQuotientSequence G S).g =
      HC.map (intervalQuotientSequence F S).g ≫
        (intervalQuotientTargetIso F H).hom.app ((functorArrows I 1 2 2).obj S)
    rw [← intervalQuotientSequence_g F S, ← intervalQuotientSequence_g G S]
    exact ((intervalQuotientTargetIso F H).hom.naturality
      ((mapFunctorArrows I 0 2 1 2 2).app S)).symm

variable (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))

/-- The canonical interval comparisons preserve the original short-exact-sequence boundary. -/
@[reassoc]
theorem intervalHomologyTargetIso_δ (S : ComposableArrows I 2)
    (n n' : ℤ) (hn : n + 1 = n') :
    H.map ((intervalQuotientSequence_shortExact F hF S).δ n n' hn) ≫
        ((intervalHomologyTargetIso F H n').app ((functorArrows I 0 1 2).obj S)).hom =
      ((intervalHomologyTargetIso F H n).app ((functorArrows I 1 2 2).obj S)).hom ≫
        (intervalQuotientSequence_shortExact G
          (fun f => by letI := hF f; infer_instance) S).δ n n' hn := by
  let A := intervalQuotientSequence F S
  let B := intervalQuotientSequence G S
  let hA : A.ShortExact := intervalQuotientSequence_shortExact F hF S
  let hB : B.ShortExact := intervalQuotientSequence_shortExact G
    (fun f => by letI := hF f; infer_instance) S
  let hM : (A.map HC).ShortExact := hA.map_of_exact HC
  let φ := intervalQuotientTargetSequenceMap F H S
  have hd := hA.delta_mapFunctor H n n' hn
  have hd' : ((A.X₃.sc n).mapHomologyIso H).inv ≫ hM.δ n n' hn =
      H.map (hA.δ n n' hn) ≫ ((A.X₁.sc n').mapHomologyIso H).inv := by
    have hw := congrArg (fun f => f ≫ ((A.X₁.sc n').mapHomologyIso H).inv) hd
    simpa only [mapHomologyFunctorIso, Category.assoc, Iso.hom_inv_id, Category.comp_id] using hw
  have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hM hB n n' hn
  simp only [intervalHomologyTargetIso_hom_app]
  change H.map (hA.δ n n' hn) ≫
      (((A.X₁.sc n').mapHomologyIso H).inv ≫ homologyMap φ.τ₁ n') =
    (((A.X₃.sc n).mapHomologyIso H).inv ≫ homologyMap φ.τ₃ n) ≫ hB.δ n n' hn
  calc
    _ = (((A.X₃.sc n).mapHomologyIso H).inv ≫ hM.δ n n' hn) ≫ homologyMap φ.τ₁ n' := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ homologyMap φ.τ₁ n') hd'.symm
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => ((A.X₃.sc n).mapHomologyIso H).inv ≫ f) hnat

/-- Exact target transport compares the entire quotient spectral object. -/
def ofMonicComplexDiagramTargetIso :
    (ofMonicComplexDiagram F hF).mapFunctor H ≅
      ofMonicComplexDiagram G (fun f => by letI := hF f; infer_instance) where
  hom :=
    { hom n := (intervalHomologyTargetIso F H n).hom
      comm n n' hn i j k f g := by
        simpa only [mapFunctor_δ, ofMonicComplexDiagram_δ] using
          intervalHomologyTargetIso_δ F H hF (mk₂ f g) n n' hn }
  inv :=
    { hom n := (intervalHomologyTargetIso F H n).inv
      comm n n' hn i j k f g := by
        apply (cancel_epi ((intervalHomologyTargetIso F H n).app (mk₁ g)).hom).1
        simp only [Category.assoc]
        rw [← intervalHomologyTargetIso_δ_assoc F H hF (mk₂ f g) n n' hn,
          Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] }
  hom_inv_id := by
    apply SpectralObject.Hom.ext
    funext n
    ext S
    exact ((intervalHomologyTargetIso F H n).app S).hom_inv_id
  inv_hom_id := by
    apply SpectralObject.Hom.ext
    funext n
    ext S
    exact ((intervalHomologyTargetIso F H n).app S).inv_hom_id

/-- The spectral-object comparison retains its canonical interval homology component. -/
@[simp]
theorem ofMonicComplexDiagramTargetIso_hom_app (n : ℤ) (S : ComposableArrows I 1) :
    ((ofMonicComplexDiagramTargetIso F H hF).hom.hom n).app S =
      ((intervalHomologyTargetIso F H n).app S).hom := rfl

/-- The whole spectral-object map preserves every original connecting morphism. -/
@[reassoc]
theorem ofMonicComplexDiagramTargetIso_δ {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (n n' : ℤ) (hn : n + 1 = n') :
    H.map ((ofMonicComplexDiagram F hF).δ f g n n' hn) ≫
        ((intervalHomologyTargetIso F H n').app (mk₁ f)).hom =
      ((intervalHomologyTargetIso F H n).app (mk₁ g)).hom ≫
        (ofMonicComplexDiagram G (fun f => by letI := hF f; infer_instance)).δ f g n n' hn :=
  (ofMonicComplexDiagramTargetIso F H hF).hom.comm n n' hn f g

end CategoryTheory.Abelian.SpectralObject
