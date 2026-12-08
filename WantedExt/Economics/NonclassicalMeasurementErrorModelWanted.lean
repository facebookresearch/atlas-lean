/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Economics

private abbrev Vec (n : ℕ) := Fin n → ℝ

private abbrev Density {A : Type} [MeasurableSpace A] (ν : Measure A) :=
  {f : A → ℝ // Measurable f ∧ (∀ a, 0 ≤ f a) ∧ Integrable f ν ∧ ∫ a, f a ∂ν = 1}

private abbrev FunctionSpace {A : Type} [MeasurableSpace A]
    (bounded : Bool) (ν : Measure A) :=
  {g : Lp ℝ 1 ν // bounded = true → MemLp (g : A → ℝ) ∞ ν}

private def compatible {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (P : Measure (A × B)) (f : B → Density ν) : Prop :=
  Measurable (fun p : A × B => (f p.2).val p.1) ∧
  P = (ν.prod (P.map Prod.snd)).withDensity
    (fun p => ENNReal.ofReal ((f p.2).val p.1)) ∧
  ∃ C : ℝ, ∀ a b, (f b).val a ≤ C

private inductive Block
  | outcome | measured | latent | instrument
  deriving DecidableEq

private abbrev Coordinate (Y X Xstar Z : Type) (i : Block) : Type :=
  match i with
  | .outcome => Y
  | .measured => X
  | .latent => Xstar
  | .instrument => Z

private instance coordinateMeasurable (Y X Xstar Z : Type)
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Xstar] [MeasurableSpace Z]
    (i : Block) : MeasurableSpace (Coordinate Y X Xstar Z i) :=
  match i with
  | .outcome => inferInstance
  | .measured => inferInstance
  | .latent => inferInstance
  | .instrument => inferInstance

private abbrev Coordinates (Y X Xstar Z : Type) (s : Finset Block) :=
  (i : s) → Coordinate Y X Xstar Z i.val

private def project {Y X Xstar Z : Type} (s : Finset Block)
    (w : Y × X × Xstar × Z) : Coordinates Y X Xstar Z s :=
  fun i => match i.val with
    | .outcome => w.1
    | .measured => w.2.1
    | .latent => w.2.2.1
    | .instrument => w.2.2.2

private noncomputable def coordinateMeasure {Y X Xstar Z : Type}
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Xstar] [MeasurableSpace Z]
    (μ : Measure Y) (νX : Measure X) (νXstar : Measure Xstar) (νZ : Measure Z)
    (i : Block) : Measure (Coordinate Y X Xstar Z i) :=
  match i with
  | .outcome => μ
  | .measured => νX
  | .latent => νXstar
  | .instrument => νZ

private noncomputable def blockMeasure {Y X Xstar Z : Type}
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Xstar] [MeasurableSpace Z]
    (μ : Measure Y) (νX : Measure X) (νXstar : Measure Xstar) (νZ : Measure Z)
    (s : Finset Block) : Measure (Coordinates Y X Xstar Z s) :=
  Measure.pi (fun i => coordinateMeasure μ νX νXstar νZ i.val)

private def allBoundedDensities {Y X Xstar Z : Type}
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Xstar] [MeasurableSpace Z]
    (μ : Measure Y) (νX : Measure X) (νXstar : Measure Xstar) (νZ : Measure Z)
    (P : Measure (Y × X × Xstar × Z)) : Prop :=
  ∀ s t : Finset Block, Disjoint s t →
    ∃ f : Coordinates Y X Xstar Z t → Density (blockMeasure μ νX νXstar νZ s),
      compatible (blockMeasure μ νX νXstar νZ s)
        (P.map (fun w => (project s w, project t w))) f

private structure DensityData {Y X Xstar Z : Type}
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Xstar] [MeasurableSpace Z]
    (μ : Measure Y) (νX : Measure X) (νXstar : Measure Xstar) (νZ : Measure Z) where
  law : Measure (Y × X × Xstar × Z)
  joint : Density (μ.prod (νX.prod (νXstar.prod νZ)))
  outcomeGivenAll : X × Xstar × Z → Density μ
  outcomeGivenLatent : Xstar → Density μ
  measurementGivenLatentInstrument : Xstar × Z → Density νX
  measurementGivenLatent : Xstar → Density νX
  instrumentGivenMeasurement : X → Density νZ
  outcomeMeasurementGivenInstrument : Z → Density (μ.prod νX)

private noncomputable def integralOperator {A B : Type}
    [MeasurableSpace A] [MeasurableSpace B] (bounded : Bool) (ν : Measure A)
    (f : B → A → ℝ) (g : FunctionSpace bounded ν) : B → ℝ :=
  fun b => ∫ a, f b a * (g.val : A → ℝ) a ∂ν

private def operatorRegular {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (bounded : Bool) (νA : Measure A) (νB : Measure B) (f : B → A → ℝ) : Prop :=
  ∀ g : FunctionSpace bounded νA,
    (∀ b, Integrable (fun a => f b a * (g.val : A → ℝ) a) νA) ∧
    AEStronglyMeasurable (integralOperator bounded νA f g) νB

private def trivialKernel {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (bounded : Bool) (νA : Measure A) (νB : Measure B) (f : B → A → ℝ) : Prop :=
  ∀ g : FunctionSpace bounded νA,
    integralOperator bounded νA f g =ᵐ[νB] 0 → g.val = 0

private noncomputable def diagonalOperator {A : Type} [MeasurableSpace A]
    (bounded : Bool) (ν : Measure A) (f : A → ℝ)
    (g : FunctionSpace bounded ν) : A → ℝ :=
  fun a => f a * (g.val : A → ℝ) a

/-- The nonclassical measurement error model with an instrument consists of a joint probability
law, coherent bounded marginal and conditional density versions, the two exclusion restrictions,
injective measurement and instrument integral operators, distinct latent outcome distributions,
and a known location functional recovering the latent regressor from its measurement density.

Supports carry their induced Lebesgue measures; the outcome support is a measurable type with a
sigma-finite dominating measure. Conditional density versions are jointly measurable and
normalized at every conditioning value. One Boolean selects `L¹` or `L¹ ∩ L∞` for every operator.
Function equality and zero kernels use almost-everywhere equality, whereas exclusions and location
normalization hold pointwise on the supports. Operator regularity makes the integrals genuine
operators on these domains, with measurable output functions at each stated outcome value.

Source: Y. Hu and S. M. Schennach, "Instrumental variable treatment of nonclassical measurement
error models", Econometrica 76(1), 195–216 (2008), Section 2, Assumptions 1–5, Definition 1,
equations (2)–(4), and the appendix operator definitions.
https://doi.org/10.1111/j.0012-9682.2008.00823.x -/
def_wanted nonclassicalMeasurementErrorModelWithInstrument
    (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ]
    (nx nz : ℕ) (X Xstar : Set (Vec nx)) (Z : Set (Vec nz))
    (hX : MeasurableSet X) (hXstar : MeasurableSet Xstar) (hZ : MeasurableSet Z)
    (bounded : Bool)
    (M : Density (Measure.comap (Subtype.val : X → Vec nx) volume) → Vec nx) :
    let νX : Measure X := Measure.comap Subtype.val volume
    let νXstar : Measure Xstar := Measure.comap Subtype.val volume
    let νZ : Measure Z := Measure.comap Subtype.val volume
    {d : DensityData μ νX νXstar νZ //
      IsProbabilityMeasure d.law ∧
      d.law = (μ.prod (νX.prod (νXstar.prod νZ))).withDensity
        (fun w => ENNReal.ofReal (d.joint.val w)) ∧
      (∃ C : ℝ, ∀ w, d.joint.val w ≤ C) ∧
      allBoundedDensities μ νX νXstar νZ d.law ∧
      compatible μ (d.law.map (fun w => (w.1, w.2))) d.outcomeGivenAll ∧
      compatible μ (d.law.map (fun w => (w.1, w.2.2.1))) d.outcomeGivenLatent ∧
      compatible νX (d.law.map (fun w => (w.2.1, w.2.2)))
        d.measurementGivenLatentInstrument ∧
      compatible νX (d.law.map (fun w => (w.2.1, w.2.2.1))) d.measurementGivenLatent ∧
      compatible νZ (d.law.map (fun w => (w.2.2.2, w.2.1))) d.instrumentGivenMeasurement ∧
      compatible (μ.prod νX) (d.law.map (fun w => ((w.1, w.2.1), w.2.2.2)))
        d.outcomeMeasurementGivenInstrument ∧
      (∀ y x xstar z,
        (d.outcomeGivenAll (x, xstar, z)).val y = (d.outcomeGivenLatent xstar).val y) ∧
      (∀ x xstar z,
        (d.measurementGivenLatentInstrument (xstar, z)).val x =
          (d.measurementGivenLatent xstar).val x) ∧
      operatorRegular bounded νXstar νX
        (fun x xstar => (d.measurementGivenLatent xstar).val x) ∧
      operatorRegular bounded νX νZ
        (fun z x => (d.instrumentGivenMeasurement x).val z) ∧
      trivialKernel bounded νXstar νX
        (fun x xstar => (d.measurementGivenLatent xstar).val x) ∧
      trivialKernel bounded νX νZ
        (fun z x => (d.instrumentGivenMeasurement x).val z) ∧
      (∀ y, operatorRegular bounded νZ νX
        (fun x z => (d.outcomeMeasurementGivenInstrument z).val (y, x))) ∧
      (∀ y (g : FunctionSpace bounded νXstar),
        MemLp (diagonalOperator bounded νXstar
          (fun xstar => (d.outcomeGivenLatent xstar).val y) g) 1 νXstar ∧
        (bounded = true → MemLp (diagonalOperator bounded νXstar
          (fun xstar => (d.outcomeGivenLatent xstar).val y) g) ∞ νXstar)) ∧
      (∀ xstar₁ xstar₂ : Xstar, xstar₁ ≠ xstar₂ →
        0 < (d.law.map Prod.fst)
          {y | (d.outcomeGivenLatent xstar₁).val y ≠
            (d.outcomeGivenLatent xstar₂).val y}) ∧
      ∀ xstar : Xstar, M (d.measurementGivenLatent xstar) = xstar.val}

end WantedExt.Economics
