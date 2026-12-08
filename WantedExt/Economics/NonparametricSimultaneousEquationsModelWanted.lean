/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

@[expose] public noncomputable section

namespace WantedExt.Economics.NonparametricSimultaneousEquationsModelWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

abbrev Coordinates (n : ℕ) := Fin n → ℝ

abbrev StructuralFunction (G K : ℕ) :=
  Coordinates G × Coordinates K → Coordinates G

def jacobianY {G K : ℕ} (r : StructuralFunction G K)
    (z : Coordinates G × Coordinates K) : Matrix (Fin G) (Fin G) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun y => r (y, z.2)) z.1).toLinearMap

def jacobianX {G K : ℕ} (r : StructuralFunction G K)
    (z : Coordinates G × Coordinates K) : Matrix (Fin G) (Fin K) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun x => r (z.1, x)) z.2).toLinearMap

def IsStructural {G K : ℕ} (r : StructuralFunction G K) : Prop :=
  ContDiff ℝ 2 r ∧
    (∀ x, Function.Bijective (fun y => r (y, x))) ∧
    ∀ z, 0 < (jacobianY r z).det

def densityMeasure {n : ℕ} (f : Coordinates n → ℝ) : Measure (Coordinates n) :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

def IsDensity {n : ℕ} (f : Coordinates n → ℝ) : Prop :=
  Measurable f ∧ (∀ z, 0 ≤ f z) ∧ (∫⁻ z, ENNReal.ofReal (f z)) = 1

def IsUnobservableDensity {G : ℕ} (f : Coordinates G → ℝ) : Prop :=
  IsDensity f ∧ ContDiff ℝ 1 f ∧ ∀ u, 0 < f u

abbrev StructuralClass (G K : ℕ) := {r : StructuralFunction G K // IsStructural r}

abbrev DensityClass (G : ℕ) := {f : Coordinates G → ℝ // IsUnobservableDensity f}

abbrev AdmissiblePair (G K : ℕ) := StructuralClass G K × DensityClass G

def reducedForm {G K : ℕ} (r : StructuralClass G K)
    (z : Coordinates K × Coordinates G) : Coordinates G :=
  (Equiv.ofBijective (fun y => r.val (y, z.1)) (r.property.2.1 z.1)).symm z.2

def densityKernel {G K : ℕ} (p : AdmissiblePair G K)
    (z : Coordinates G × Coordinates K) : ℝ :=
  p.2.val (p.1.val z) * |(jacobianY p.1.val z).det|

def generatedDensity {G K : ℕ} (fX : Coordinates K → ℝ)
    (p : AdmissiblePair G K) (z : Coordinates G × Coordinates K) : ℝ :=
  densityKernel p z * fX z.2

def observationallyEquivalent {G K : ℕ} (fX : Coordinates K → ℝ)
    (p q : AdmissiblePair G K) : Prop :=
  ∀ z, generatedDensity fX p z = generatedDensity fX q z

def IsIdentified {G K : ℕ} (fX : Coordinates K → ℝ)
    (p : AdmissiblePair G K) : Prop :=
  ∀ q : AdmissiblePair G K, observationallyEquivalent fX p q → q = p

def endogenousInverse {G K : ℕ} (r : StructuralClass G K)
    (z : Coordinates G × Coordinates K) : Matrix (Fin G) (Fin G) ℝ :=
  letI := Matrix.invertibleOfIsUnitDet (jacobianY r.val z)
    (isUnit_iff_ne_zero.mpr (ne_of_gt (r.property.2.2 z)))
  ⅟ (jacobianY r.val z)

def auxiliaryA {G K : ℕ} (r rt : StructuralClass G K)
    (z : Coordinates G × Coordinates K) : Matrix (Fin G) (Fin K) ℝ :=
  jacobianX r.val z - jacobianY r.val z * endogenousInverse rt z * jacobianX rt.val z

def coordinateGradient {n : ℕ} (f : Coordinates n → ℝ)
    (u : Coordinates n) : Coordinates n :=
  fun i => fderiv ℝ f u (Pi.single i 1)

def score {G K : ℕ} (r : StructuralClass G K) (fU : DensityClass G)
    (z : Coordinates G × Coordinates K) : Coordinates G :=
  coordinateGradient (fun u => Real.log (fU.val u)) (r.val z)

def logJacobian {G K : ℕ} (r : StructuralClass G K)
    (z : Coordinates G × Coordinates K) : ℝ :=
  Real.log |(jacobianY r.val z).det|

def auxiliaryB {G K : ℕ} (r rt : StructuralClass G K)
    (z : Coordinates G × Coordinates K) : Coordinates K :=
  let dx := coordinateGradient (fun x => logJacobian r (z.1, x)) z.2 -
    coordinateGradient (fun x => logJacobian rt (z.1, x)) z.2
  let dy := coordinateGradient (fun y => logJacobian r (y, z.2)) z.1 -
    coordinateGradient (fun y => logJacobian rt (y, z.2)) z.1
  fun j => -dx j + ∑ i, dy i * (endogenousInverse rt z * jacobianX rt.val z) i j

structure SEMConditions {G K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → Coordinates G) (X : Ω → Coordinates K)
    (U : Ω → Coordinates G) (fX : Coordinates K → ℝ)
    (r : StructuralClass G K) (fU : DensityClass G) : Prop where
  probability : IsProbabilityMeasure P
  measurableY : Measurable Y
  measurableX : Measurable X
  measurableU : Measurable U
  equation : ∀ ω, U ω = r.val (Y ω, X ω)
  independent : IndepFun U X P
  densityX : IsDensity fX
  continuousX : Continuous fX
  positiveX : ∀ x, 0 < fX x
  supportX : (densityMeasure fX).support = Set.univ
  lawU : P.map U = densityMeasure fU.val
  lawX : P.map X = densityMeasure fX
  lawYX : P.map (fun ω => (Y ω, X ω)) =
    volume.withDensity (fun z => ENNReal.ofReal (generatedDensity fX (r, fU) z))

abbrev ModelPredicate (G K : ℕ) (Ω : Type*) [MeasurableSpace Ω] :=
  Measure Ω → (Ω → Coordinates G) → (Ω → Coordinates K) → (Ω → Coordinates G) →
    (Coordinates K → ℝ) → StructuralClass G K → DensityClass G → Prop

/-- **Nonparametric simultaneous equations model** `U = r(Y, X)`, for a supplied
structural function `r` in `StructuralClass` and density `fU` in `DensityClass`.
The wanted object is a predicate on the supplied inputs, specified exactly by
`SEMConditions`; it does not assert that arbitrary inputs satisfy those conditions.
The accompanying definitions specify the admissible classes, reduced form, generated
density, observational equivalence, identification, and the quantities `A`, `b`, and `s`.

Coordinates are `Fin n → ℝ`, with product coordinates for `ℝ^(G+K)` and `ℝ^(K+G)`.
Random variables are measurable on a probability space, and the equation holds pointwise.
Densities are measurable, nonnegative, and normalized relative to Lebesgue measure;
their pushforward laws, including the joint observable law for the supplied pair,
are model conditions. The known exogenous density is continuous with full support and
strictly positive everywhere, retaining the page's explicit cancellation convention;
full support alone does not imply this positivity. Structural determinants are positive,
fixing orientation. Identification is a defined predicate, not a model assumption.

Source: R. L. Matzkin, "Identification in nonparametric simultaneous equations models",
*Econometrica* 76(5):945–978 (2008), https://doi.org/10.3982/ECTA5940,
§2, equations (2.1)–(2.3), and §3, Definitions 3.1–3.2, equation (3.1), and the definitions
of `A`, `b`, and `s` preceding Theorem 3.1. Observational equivalence here means pointwise
equality of generated densities; the source uses distribution functions. -/
def_wanted nonparametricSimultaneousEquationsModel (G K : ℕ) (Ω : Type*)
    [MeasurableSpace Ω] :
    {isModel : ModelPredicate G K Ω //
      ∀ (P : Measure Ω) (Y : Ω → Coordinates G) (X : Ω → Coordinates K)
        (U : Ω → Coordinates G) (fX : Coordinates K → ℝ)
        (r : StructuralClass G K) (fU : DensityClass G),
        isModel P Y X U fX r fU ↔ SEMConditions P Y X U fX r fU}

end WantedExt.Economics.NonparametricSimultaneousEquationsModelWanted
