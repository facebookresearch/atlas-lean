/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.ArrowVertexModels
import MathlibExt.CategoryTheory.Abelian.Ext.FullyFaithfulDegreeOne
import MathlibExtTest.CategoryTheory.Abelian.Ext.ArrowNonscalarExtensionTests
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.LinearAlgebra.Basis.VectorSpace

meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Exact loop inflation need not preserve injective diagrams

Projection from `Fin 2 × SingleObj (Multiplicative ℕ)` to `Fin 2` is full
and essentially surjective, and identifies distinct loop morphisms.
Its pullback on diagrams is exact and fully faithful. The existing
degree-one Ext reflection theorem applies to it without a hypothesis
that injective objects are preserved.

The identity-arrow rational diagram is injective before inflation. After
inflation its loops are trivial. The polynomial loop diagram has loop
operator multiplication by `X`, a monic map multiplication by `X-1`, and
evaluation at `1` into the trivial rational diagram. An equivariant
extension of evaluation would kill `X-1`, contradicting its required
value `1`. This is an injectivity control, not a polynomial Ext-algebra
calculation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows Abelian
open CategoryTheory.ArrowVertex

namespace ArrowLoopInflationInjectiveControlTests

abbrev Base := ModuleCat.{0} ℚ
abbrev Loop := SingleObj (Multiplicative ℕ)
abbrev Index := Fin 2 × Loop
abbrev VertexDiagrams := Diagrams Base
abbrev LoopDiagrams := Index ⥤ Base
abbrev Q : Base := ModuleCat.of ℚ ℚ
abbrev P : Base := ModuleCat.of ℚ ℚ[X]

abbrev projection : Index ⥤ Fin 2 := CategoryTheory.Prod.fst _ _
abbrev inflation : VertexDiagrams ⥤ LoopDiagrams :=
  (Functor.whiskeringLeft Index (Fin 2) Base).obj projection

def firstPoint : Index := (0, SingleObj.star (Multiplicative ℕ))
def idleLoop : firstPoint ⟶ firstPoint :=
  (𝟙 (0 : Fin 2)) ×ₘ Multiplicative.ofAdd 0
def generatorLoop : firstPoint ⟶ firstPoint :=
  (𝟙 (0 : Fin 2)) ×ₘ Multiplicative.ofAdd 1

theorem generator_ne_idle : generatorLoop ≠ idleLoop := by
  intro h
  have hn := congrArg (fun f : firstPoint ⟶ firstPoint => f.2.toAdd) h
  change (1 : ℕ) = 0 at hn
  exact Nat.one_ne_zero hn

theorem projection_collapses_loops : projection.map generatorLoop = projection.map idleLoop :=
  rfl

private instance projection_full : projection.Full where
  map_surjective {X Y} f := ⟨f ×ₘ (1 : X.2 ⟶ Y.2), rfl⟩

private instance projection_essSurj : projection.EssSurj where
  mem_essImage i := ⟨(i, SingleObj.star (Multiplicative ℕ)), ⟨Iso.refl _⟩⟩

theorem projection_not_faithful : ¬ projection.Faithful := by
  intro h
  letI := h
  exact generator_ne_idle (projection.map_injective projection_collapses_loops)

private def uninflate {F G : VertexDiagrams} (η : inflation.obj F ⟶ inflation.obj G) :
    F ⟶ G where
  app i := η.app (i, SingleObj.star (Multiplicative ℕ))
  naturality f := η.naturality (f ×ₘ 𝟙 (SingleObj.star (Multiplicative ℕ)))

private instance inflation_full : inflation.Full where
  map_surjective η := ⟨uninflate η, by
    ext z
    rcases z with ⟨i, j⟩
    cases j
    rfl⟩

private instance inflation_faithful : inflation.Faithful where
  map_injective h := by
    ext i
    exact NatTrans.congr_app h (i, SingleObj.star (Multiplicative ℕ))

-- This is the native vector-space splitting argument in the base category.
private instance q_injective : Injective Q where
  factors g f hf := by
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp r), ?_⟩
    apply ModuleCat.hom_ext
    change (g.hom.comp r).comp f.hom = g.hom
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

theorem identity_diagram_injective : Injective ((diagonal Base).obj Q) :=
  Injective.injective_of_adjoint (evalTargetAdjunction Base) Q

-- Enough injectives for the reflection theorem are earned from the two
-- exact evaluation adjunctions and native ModuleCat presentations.
private instance vertexDiagrams_enoughInjectives : EnoughInjectives VertexDiagrams where
  presentation M := by
    let J₀ := Injective.under (M.obj' 0)
    let J₁ := Injective.under (M.obj' 1)
    let a : M ⟶ (diagonal Base).obj J₁ :=
      ComposableArrows.homMk₁ (M.map' 0 1 ≫ Injective.ι (M.obj' 1))
        (Injective.ι (M.obj' 1)) (by simp)
    let b : M ⟶ (source Base).obj J₀ :=
      ComposableArrows.homMk₁ (Injective.ι (M.obj' 0)) 0 (by simp [source])
    letI : Injective ((diagonal Base).obj J₁) :=
      Injective.injective_of_adjoint (evalTargetAdjunction Base) J₁
    letI : Injective ((source Base).obj J₀) :=
      Injective.injective_of_adjoint (evalSourceAdjunction Base) J₀
    refine ⟨{ J := (diagonal Base).obj J₁ ⊞ (source Base).obj J₀
              f := biprod.lift a b
              mono := ?_ }⟩
    haveI : ∀ i : Fin 2, Mono ((biprod.lift a b).app i) := by
      intro i
      fin_cases i
      · have h := NatTrans.congr_app (biprod.lift_snd a b) 0
        simp only [NatTrans.comp_app] at h
        exact mono_of_mono_fac h
      · have h := NatTrans.congr_app (biprod.lift_fst a b) 1
        simp only [NatTrans.comp_app] at h
        exact mono_of_mono_fac h
    exact NatTrans.mono_of_mono_app _

def polynomialX : End P := .of (ModuleCat.ofHom (LinearMap.mulLeft ℚ Polynomial.X))
def polynomialXMinusOne : End P :=
  .of (ModuleCat.ofHom (LinearMap.mulLeft ℚ (Polynomial.X - 1)))

def polynomialLoop : Loop ⥤ Base :=
  SingleObj.functor ((powersHom (End P)) polynomialX)

def polynomialDiagram : LoopDiagrams := CategoryTheory.Prod.snd (Fin 2) Loop ⋙ polynomialLoop

def inflatedIdentity : LoopDiagrams := inflation.obj ((diagonal Base).obj Q)

theorem polynomialX_commutes_XMinusOne : Commute polynomialXMinusOne polynomialX := by
  change polynomialXMinusOne * polynomialX = polynomialX * polynomialXMinusOne
  apply (End.homEquiv P).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change (Polynomial.X - 1) * (Polynomial.X * p) =
    Polynomial.X * ((Polynomial.X - 1) * p)
  ring

def multiplicationXMinusOne : polynomialDiagram ⟶ polynomialDiagram where
  app _ := polynomialXMinusOne.asHom
  naturality f := by
    change (polynomialX ^ f.2.toAdd).asHom ≫ polynomialXMinusOne.asHom =
      polynomialXMinusOne.asHom ≫ (polynomialX ^ f.2.toAdd).asHom
    exact congrArg End.asHom ((polynomialX_commutes_XMinusOne.pow_right f.2.toAdd).eq)

def evaluationAtOne : P ⟶ Q := ModuleCat.ofHom (Polynomial.aeval (1 : ℚ)).toLinearMap

private theorem polynomialX_evaluation : polynomialX.asHom ≫ evaluationAtOne =
    evaluationAtOne := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change Polynomial.aeval (1 : ℚ) (Polynomial.X * p) = Polynomial.aeval (1 : ℚ) p
  simp

private theorem polynomialX_pow_evaluation (n : ℕ) :
    (polynomialX ^ n).asHom ≫ evaluationAtOne = evaluationAtOne := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, End.mul_asHom, Category.assoc, ih]
      exact polynomialX_evaluation

def evaluationDiagram : polynomialDiagram ⟶ inflatedIdentity where
  app _ := evaluationAtOne
  naturality f := by
    change (polynomialX ^ f.2.toAdd).asHom ≫ evaluationAtOne = evaluationAtOne ≫ 𝟙 Q
    rw [Category.comp_id]
    exact polynomialX_pow_evaluation f.2.toAdd

private theorem XMinusOne_ne_zero : (Polynomial.X - 1 : ℚ[X]) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff 1) h
  norm_num at hc

private instance multiplicationXMinusOne_mono : Mono multiplicationXMinusOne := by
  haveI : ∀ z : Index, Mono (multiplicationXMinusOne.app z) := by
    intro z
    change Mono polynomialXMinusOne.asHom
    apply (ModuleCat.mono_iff_injective _).mpr
    intro p q h
    change (Polynomial.X - 1) * p = (Polynomial.X - 1) * q at h
    exact mul_left_cancel₀ XMinusOne_ne_zero h
  exact NatTrans.mono_of_mono_app _

theorem evaluation_raw_unit : evaluationAtOne (1 : P) = 1 := by
  change Polynomial.aeval (1 : ℚ) 1 = 1
  exact map_one _

theorem polynomialDiagram_generator : polynomialDiagram.map generatorLoop = polynomialX.asHom := by
  change (polynomialX ^ (1 : ℕ)).asHom = polynomialX.asHom
  rw [pow_one]

theorem no_equivariant_extension :
    ¬ ∃ l : polynomialDiagram ⟶ inflatedIdentity,
      multiplicationXMinusOne ≫ l = evaluationDiagram := by
  rintro ⟨l, hl⟩
  have hn := l.naturality generatorLoop
  rw [polynomialDiagram_generator] at hn
  change polynomialX.asHom ≫ l.app firstPoint = l.app firstPoint ≫ 𝟙 Q at hn
  have hx : l.app firstPoint Polynomial.X = l.app firstPoint (1 : P) := by
    have h := congrArg (fun f : P ⟶ Q => f (1 : P)) hn
    change l.app firstPoint (Polynomial.X * 1) = l.app firstPoint (1 : P) at h
    simpa only [mul_one] using h
  have hz : l.app firstPoint (Polynomial.X - 1) = 0 := by
    change (l.app firstPoint).hom (Polynomial.X - 1) = 0
    rw [map_sub, hx, sub_self]
  have he := NatTrans.congr_app hl firstPoint
  have h := congrArg (fun f : P ⟶ Q => f (1 : P)) he
  change l.app firstPoint ((Polynomial.X - 1) * 1) = evaluationAtOne (1 : P) at h
  rw [mul_one, hz, evaluation_raw_unit] at h
  exact zero_ne_one h

theorem inflatedIdentity_not_injective : ¬ Injective inflatedIdentity := by
  intro h
  letI := h
  exact no_equivariant_extension (Injective.factors evaluationDiagram multiplicationXMinusOne)

theorem inflation_does_not_preserve_injectives : ¬ inflation.PreservesInjectiveObjects := by
  intro h
  letI := h
  exact inflatedIdentity_not_injective
    (inflation.injective_obj_of_injective identity_diagram_injective)

local instance : HasExt.{1} VertexDiagrams := HasExt.standard _
local instance : HasExt.{1} LoopDiagrams := HasExt.standard _

def inflatedNonzeroClass : Ext.{1}
    (inflation.obj ((source Base).obj ArrowNonscalarExtensionTests.A))
    (inflation.obj ((target Base).obj ArrowNonscalarExtensionTests.B)) 1 :=
  ArrowNonscalarExtensionTests.originalClass.mapExactFunctor inflation

theorem inflated_class_ne_zero : inflatedNonzeroClass ≠ 0 := by
  intro h
  let F := inflation.mapExtAddHom ((source Base).obj ArrowNonscalarExtensionTests.A)
    ((target Base).obj ArrowNonscalarExtensionTests.B) 1
  apply ArrowNonscalarExtensionTests.originalClass_ne_zero
  apply inflation.mapExtAddHom_one_injective
    ((source Base).obj ArrowNonscalarExtensionTests.A)
    ((target Base).obj ArrowNonscalarExtensionTests.B)
  exact h.trans (map_zero F).symm

example : projection.Full ∧ projection.EssSurj ∧ (¬ projection.Faithful) ∧
    PreservesFiniteLimits inflation ∧ PreservesFiniteColimits inflation ∧
    Injective ((diagonal Base).obj Q) ∧ (¬ Injective inflatedIdentity) ∧
    (¬ inflation.PreservesInjectiveObjects) ∧ Mono multiplicationXMinusOne ∧
    evaluationAtOne (1 : P) = 1 ∧
    (¬ ∃ l : polynomialDiagram ⟶ inflatedIdentity,
      multiplicationXMinusOne ≫ l = evaluationDiagram) ∧ inflatedNonzeroClass ≠ 0 :=
  ⟨inferInstance, inferInstance, projection_not_faithful, inferInstance, inferInstance,
    identity_diagram_injective, inflatedIdentity_not_injective,
    inflation_does_not_preserve_injectives, inferInstance, evaluation_raw_unit,
    no_equivariant_extension, inflated_class_ne_zero⟩

end ArrowLoopInflationInjectiveControlTests
