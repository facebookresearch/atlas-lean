/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExactFunctorHomologySequenceCharts
public import MathlibExt.Algebra.Homology.ShortComplex.SnakeExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exact-functor transport of the original ordinary connecting morphism

The native mapped short exact sequence has its own native snake input.
Actual homology, opcycle and cycle charts map this input to the exact image
of the original snake input. Their three vertical squares are the original
projection characteristics. Native snake naturality and exact snake transport
therefore give the actual connecting-morphism comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex.HomologySequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- **Actual mapped original short exact sequence.**

For exact additive \(F:C\to D\), the original sequence
\(0\to K_1\to K_2\to K_3\to0\) maps to its actual short exact sequence
\(0\to F_cK_1\to F_cK_2\to F_cK_3\to0\).

Source: derived here.
-/
def exactFunctorShortExact :
    (S.map (F.mapHomologicalComplex c)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have hi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  change ((S.map (HomologicalComplex.eval C c i)).map F).ShortExact
  exact hi.map_of_exact F

/-- **The actual mapped homology snake comparison.**

For \(c(i,j)\), the native charts define a morphism from the native snake input
of \(F_cS\) to the exact image of the original snake input of \(S\). Its four
rows are the actual homology, opcycle, cycle and homology maps.

Source: derived here.
-/
def exactFunctorSnakeHom (i j : I) (hij : c.Rel i j) :
    snakeInput (exactFunctorShortExact F hS) i j hij ⟶
      ShortComplex.SnakeInput.mapExact F (snakeInput hS i j hij) where
  f₀ := (S.mapNatIso (CategoryTheory.Functor.complexHomologyFunctorIso F c i)).hom
  f₁ := (S.mapNatIso (homologySequenceOpcyclesNatIso F i)).hom
  f₂ := (S.mapNatIso (homologySequenceCyclesNatIso F j)).hom
  f₃ := (S.mapNatIso (CategoryTheory.Functor.complexHomologyFunctorIso F c j)).hom
  comm₀₁ := by
    apply ShortComplex.hom_ext
    · exact (homologySequenceOpcyclesIso_homologyι_hom F S.X₁ i).symm
    · exact (homologySequenceOpcyclesIso_homologyι_hom F S.X₂ i).symm
    · exact (homologySequenceOpcyclesIso_homologyι_hom F S.X₃ i).symm
  comm₁₂ := by
    apply ShortComplex.hom_ext
    · exact (homologySequenceOpcyclesToCycles_naturality F S.X₁ i j).symm
    · exact (homologySequenceOpcyclesToCycles_naturality F S.X₂ i j).symm
    · exact (homologySequenceOpcyclesToCycles_naturality F S.X₃ i j).symm
  comm₂₃ := by
    apply ShortComplex.hom_ext
    · exact (homologySequenceCyclesIso_hom_homologyπ F S.X₁ j).symm
    · exact (homologySequenceCyclesIso_hom_homologyπ F S.X₂ j).symm
    · exact (homologySequenceCyclesIso_hom_homologyπ F S.X₃ j).symm

/-- **Exact functors retain the original ordinary connecting map.**

Let \(\epsilon\) be the native original homology comparison and
\(\delta_S:H_iK_3\to H_jK_1\) the native boundary of the original sequence.
For exact additive \(F:C\to D\),
\[
\epsilon_j(K_1)\circ\delta_{F_cS}
=F(\delta_S)\circ\epsilon_i(K_3).
\]

Source: derived here.
-/
@[reassoc]
theorem exactFunctor_δ (i j : I) (hij : c.Rel i j) :
    (exactFunctorShortExact F hS).δ i j hij ≫
        (CategoryTheory.Functor.complexHomologyFunctorIso F c j).hom.app S.X₁ =
      (CategoryTheory.Functor.complexHomologyFunctorIso F c i).hom.app S.X₃ ≫
        F.map (hS.δ i j hij) := by
  have h := ShortComplex.SnakeInput.naturality_δ (exactFunctorSnakeHom F hS i j hij)
  change (exactFunctorShortExact F hS).δ i j hij ≫
      (CategoryTheory.Functor.complexHomologyFunctorIso F c j).hom.app S.X₁ =
    (CategoryTheory.Functor.complexHomologyFunctorIso F c i).hom.app S.X₃ ≫
      (ShortComplex.SnakeInput.mapExact F (snakeInput hS i j hij)).δ at h
  rw [ShortComplex.SnakeInput.mapExact_δ] at h
  exact h

/-- **Actual mapped boundary in the original homology coordinates.**

The same boundary is the conjugate
\(\delta_{F_cS}=\epsilon_j(K_1)^{-1}\circ F(\delta_S)\circ\epsilon_i(K_3)\).

Source: derived here.
-/
theorem exactFunctor_δ_conjugation (i j : I) (hij : c.Rel i j) :
    (exactFunctorShortExact F hS).δ i j hij =
      (CategoryTheory.Functor.complexHomologyFunctorIso F c i).hom.app S.X₃ ≫
        F.map (hS.δ i j hij) ≫
        (CategoryTheory.Functor.complexHomologyFunctorIso F c j).inv.app S.X₁ := by
  apply (cancel_mono
    (CategoryTheory.Functor.complexHomologyFunctorIso F c j).hom.app S.X₁).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact exactFunctor_δ F hS i j hij

end HomologicalComplex.HomologySequence
