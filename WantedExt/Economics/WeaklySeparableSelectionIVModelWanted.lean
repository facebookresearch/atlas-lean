/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Covariance

/-!
# The instrumental variable model with weakly separable selection

The instrumental variable model of Mogstad, Santos and Torgovitsky with a binary treatment chosen
by a weakly separable selection equation, in its normalized form, with the marginal treatment
response (MTR) functions, target parameters written as weighted integrals of a candidate pair of
MTR functions, and IV-like estimands. The treatment is `Bool`-valued, with `true` for `1`, and the
covariates `Z = (X, Z₀)` are a pair of real vectors.

## References

* M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference about
  policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.1–§2.3,
  https://doi.org/10.3982/ECTA15463.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Economics.WeaklySeparableSelectionIVModelWanted

open MeasureTheory ProbabilityTheory

/-- The instrumental variable model with a binary treatment and weakly separable selection, in its
normalized form, on a probability space `(Ω, P)` with `Ω` standard Borel. The observables are an
outcome `Y ∈ ℝ`, a treatment `D` (with `true` for `1`) and covariates `Z = (X, Z₀)`, with controls
`X ∈ ℝ^dx` and instruments `Z₀ ∈ ℝ^dz₀` (the source's `Z ∈ ℝ^dz` with `dz = dx + dz₀`); the
unobservables are potential outcomes `Y₀, Y₁ ∈ ℝ` and a selection variable `U ∈ ℝ`. The maps
`X, Z₀, Y₀, Y₁, U` and `ν` are measurable, `Y = DY₁ + (1 - D)Y₀` and `D = 1[ν(Z) - U ≥ 0]`, and:
- (I.1) `U` is conditionally independent of `Z₀` given `X`;
- (I.2) for `d ∈ {0, 1}`, `E[Y_d | Z, U] = E[Y_d | X, U]` almost surely and `E[Y_d²] < ∞`;
- (I.3) for almost every `x`, the conditional distribution of `U` given `X = x` has no atoms;
- (normalization) for almost every `z`, the conditional distribution of `U` given `Z = z` is
  uniform on `[0, 1]`, and `ν` takes values in `[0, 1]`.

The source obtains the normalization by replacing `U` by `F_{U|X}(U | X)` and `ν(Z)` by
`F_{U|X}(ν(Z) | X)`, values of a conditional distribution function, which lie in `[0, 1]`.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.1, (1)–(4)
and Assumptions I, pp. 1592–1593, https://doi.org/10.3982/ECTA15463. -/
structure IVModel (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (dx dz₀ : ℕ) where
  Y : Ω → ℝ
  D : Ω → Bool
  X : Ω → Fin dx → ℝ
  Z₀ : Ω → Fin dz₀ → ℝ
  Y₀ : Ω → ℝ
  Y₁ : Ω → ℝ
  U : Ω → ℝ
  ν : (Fin dx → ℝ) × (Fin dz₀ → ℝ) → ℝ
  measurable_X : Measurable X
  measurable_Z₀ : Measurable Z₀
  measurable_Y₀ : Measurable Y₀
  measurable_Y₁ : Measurable Y₁
  measurable_U : Measurable U
  measurable_ν : Measurable ν
  outcome_eq : ∀ a, Y a = if D a then Y₁ a else Y₀ a
  selection_iff : ∀ a, D a = true ↔ 0 ≤ ν (X a, Z₀ a) - U a
  condIndepFun : CondIndepFun (MeasurableSpace.comap X inferInstance) measurable_X.comap_le U Z₀ P
  condExp_eq : ∀ d : Bool,
    condExp (MeasurableSpace.comap (fun a => ((X a, Z₀ a), U a)) inferInstance) P
        (fun a => if d then Y₁ a else Y₀ a) =ᵐ[P]
      condExp (MeasurableSpace.comap (fun a => (X a, U a)) inferInstance) P
        (fun a => if d then Y₁ a else Y₀ a)
  memLp_two : ∀ d : Bool, MemLp (fun a => if d then Y₁ a else Y₀ a) 2 P
  noAtoms : ∀ᵐ x ∂(P.map X), NoAtoms (condDistrib U X P x)
  condDistrib_eq_uniform : ∀ᵐ z ∂(P.map fun a => (X a, Z₀ a)),
    condDistrib U (fun a => (X a, Z₀ a)) P z = volume.restrict (Set.Icc 0 1)
  ν_mem_Icc : ∀ z, ν z ∈ Set.Icc (0 : ℝ) 1

namespace IVModel

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {dx dz₀ : ℕ}

def Z (M : IVModel Ω P dx dz₀) (a : Ω) : (Fin dx → ℝ) × (Fin dz₀ → ℝ) :=
  (M.X a, M.Z₀ a)

def potentialOutcome (M : IVModel Ω P dx dz₀) (d : Bool) : Ω → ℝ :=
  fun a => if d then M.Y₁ a else M.Y₀ a

def treatmentIndicator (M : IVModel Ω P dx dz₀) : Ω → ℝ :=
  fun a => if M.D a then 1 else 0

/-- A pair `m = (m₀, m₁)` of real functions of `(u, x) ∈ ℝ × ℝ^dx` is the pair of marginal treatment
response (MTR) functions of the model `M`: for `d ∈ {0, 1}`, `m_d` is jointly measurable and
`m_d(U, X) = E[Y_d | U, X]` almost surely. The source defines `m_d(u, x) = E[Y_d | U = u, X = x]`;
this predicate asks that `m_d` be a jointly measurable version of that conditional expectation.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.1, (5),
p. 1593, https://doi.org/10.3982/ECTA15463. -/
def IsMTRPair (M : IVModel Ω P dx dz₀) (m : Bool → ℝ → (Fin dx → ℝ) → ℝ) : Prop :=
  ∀ d : Bool, Measurable (fun p : ℝ × (Fin dx → ℝ) => m d p.1 p.2) ∧
    (fun a => m d (M.U a) (M.X a)) =ᵐ[P]
      condExp (MeasurableSpace.comap (fun a => (M.U a, M.X a)) inferInstance) P
        (M.potentialOutcome d)

/-- The marginal treatment effect `m₁ - m₀` of a pair `m = (m₀, m₁)` of real functions of
`(u, x) ∈ ℝ × ℝ^dx`, at `(u, x)`: `m₁(u, x) - m₀(u, x)`.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.1, p. 1593,
https://doi.org/10.3982/ECTA15463. -/
def marginalTreatmentEffect (m : Bool → ℝ → (Fin dx → ℝ) → ℝ) (u : ℝ) (x : Fin dx → ℝ) : ℝ :=
  m true u x - m false u x

/-- The target parameter of the model `M` with weight functions `ω₀, ω₁` of `(u, z)` and an
integrating measure `μ`, as a function of a candidate pair `m = (m₀, m₁)` of MTR functions:
`β = E[∫_{[0,1]} m₀(u, X) ω₀(u, Z) dμ(u)] + E[∫_{[0,1]} m₁(u, X) ω₁(u, Z) dμ(u)]`.
The integrals are Bochner integrals, which take the value `0` for a non-integrable integrand. The
source takes the weights identified and `μ` a measure on `[0, 1]` chosen by the researcher; here
`μ` is a measure on `ℝ` and the inner integrals are over `[0, 1]`.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.2, (6),
p. 1594, https://doi.org/10.3982/ECTA15463. -/
def targetParameter (M : IVModel Ω P dx dz₀) (μ : Measure ℝ)
    (ω : Bool → ℝ → (Fin dx → ℝ) × (Fin dz₀ → ℝ) → ℝ) (m : Bool → ℝ → (Fin dx → ℝ) → ℝ) : ℝ :=
  (∫ a, (∫ u in Set.Icc (0 : ℝ) 1, m false u (M.X a) * ω false u (M.Z a) ∂μ) ∂P) +
    ∫ a, (∫ u in Set.Icc (0 : ℝ) 1, m true u (M.X a) * ω true u (M.Z a) ∂μ) ∂P

/-- A real function `s` of the treatment (with `true` for `1`) and the covariates `z = (x, z₀)` is
an IV-like specification of the model `M`: `s` is measurable and `E[s(D, Z)²] < ∞`. The source
also requires `s` to be identified (or known), which this predicate does not express.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.3,
Proposition 1, p. 1596, https://doi.org/10.3982/ECTA15463. -/
def IsIVLikeSpecification (M : IVModel Ω P dx dz₀)
    (s : Bool × ((Fin dx → ℝ) × (Fin dz₀ → ℝ)) → ℝ) : Prop :=
  Measurable s ∧ MemLp (fun a => s (M.D a, M.Z a)) 2 P

/-- The IV-like estimand `β_s = E[s(D, Z) Y]` of a real function `s` of the treatment (with `true`
for `1`) and the covariates `z = (x, z₀)`, in the model `M`; the integral is a Bochner integral.
The source calls `s` an IV-like specification when it is identified (or known), measurable and
`E[s(D, Z)²] < ∞`; `IsIVLikeSpecification` records the last two conditions.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.3,
Proposition 1, p. 1596, https://doi.org/10.3982/ECTA15463. -/
def ivLikeEstimand (M : IVModel Ω P dx dz₀) (s : Bool × ((Fin dx → ℝ) × (Fin dz₀ → ℝ)) → ℝ) :
    ℝ :=
  ∫ a, s (M.D a, M.Z a) * M.Y a ∂P

/-- In the model `M`, the propensity score is `ν`: `P(D = 1 | Z) = ν(Z)` almost surely.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.1, (4),
p. 1593, https://doi.org/10.3982/ECTA15463. -/
theorem_wanted condExp_treatmentIndicator_ae_eq (M : IVModel Ω P dx dz₀) :
    condExp (MeasurableSpace.comap M.Z inferInstance) P M.treatmentIndicator =ᵐ[P]
      fun a => M.ν (M.Z a)

/-- In the model `M`, for the pair `m` of MTR functions, the weights `ω₁ = 1` and `ω₀ = -1` with
Lebesgue measure give the average treatment effect: the target parameter is `E[Y₁ - Y₀]`.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.2, p. 1594,
and Table I, p. 1595, https://doi.org/10.3982/ECTA15463. -/
theorem_wanted targetParameter_averageTreatmentEffect (M : IVModel Ω P dx dz₀)
    {m : Bool → ℝ → (Fin dx → ℝ) → ℝ} (hm : M.IsMTRPair m) :
    M.targetParameter volume (fun d _ _ => if d then 1 else -1) m =
      ∫ a, (M.Y₁ a - M.Y₀ a) ∂P

/-- In the model `M`, for `u ∈ [0, 1]` and a pair `m` of functions with `m₀(u, X)` and `m₁(u, X)`
integrable, the point mass at `u` with the weights `ω₁ = 1` and `ω₀ = -1` gives the marginal
treatment effect at `u` averaged over `X`: the target parameter is `E[m₁(u, X) - m₀(u, X)]`.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.2, p. 1594,
and Table I, p. 1595, https://doi.org/10.3982/ECTA15463. -/
theorem_wanted targetParameter_dirac (M : IVModel Ω P dx dz₀) (m : Bool → ℝ → (Fin dx → ℝ) → ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (h₀ : Integrable (fun a => m false u (M.X a)) P)
    (h₁ : Integrable (fun a => m true u (M.X a)) P) :
    M.targetParameter (Measure.dirac u) (fun d _ _ => if d then 1 else -1) m =
      ∫ a, marginalTreatmentEffect m u (M.X a) ∂P

/-- In the model `M` with a scalar instrument `Z₀` (`dz₀ = 1`) with `E[Z₀²] < ∞` and
`Cov(D, Z₀) ≠ 0`, the function `s(d, z) = (z₀ - E[Z₀]) / Cov(D, Z₀)` is measurable with
`E[s(D, Z)²] < ∞`, and its IV-like estimand is the linear IV slope `Cov(Y, Z₀) / Cov(D, Z₀)`.

Source: M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference
about policy relevant treatment parameters", Econometrica 86(5), 1589–1619 (2018), §2.3, (7) and
(10), p. 1596, https://doi.org/10.3982/ECTA15463. The source applies Proposition 1 to (10) without
stating `E[Z₀²] < ∞`; that hypothesis is this formalization's choice. -/
theorem_wanted ivLikeEstimand_linearIVSlope (M : IVModel Ω P dx 1)
    (hZ₀ : MemLp (fun a => M.Z₀ a 0) 2 P)
    (hcov : covariance M.treatmentIndicator (fun a => M.Z₀ a 0) P ≠ 0) :
    M.IsIVLikeSpecification (fun p => (p.2.2 0 - ∫ a, M.Z₀ a 0 ∂P) /
        covariance M.treatmentIndicator (fun a => M.Z₀ a 0) P) ∧
      M.ivLikeEstimand (fun p => (p.2.2 0 - ∫ a, M.Z₀ a 0 ∂P) /
          covariance M.treatmentIndicator (fun a => M.Z₀ a 0) P) =
        covariance M.Y (fun a => M.Z₀ a 0) P /
          covariance M.treatmentIndicator (fun a => M.Z₀ a 0) P

end IVModel

end WantedExt.Economics.WeaklySeparableSelectionIVModelWanted
