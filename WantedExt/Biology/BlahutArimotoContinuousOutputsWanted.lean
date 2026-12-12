/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

@[expose] public section

namespace WantedExt.Biology.BlahutArimotoContinuousOutputsWanted

open MeasureTheory InformationTheory
open scoped ENNReal NNReal BigOperators Topology

/-- A response vector in `ℝ^d`. -/
abbrev Response (d : ℕ) := Fin d → ℝ

/-- The entire input simplex on `m + 1` doses, including zero weights. -/
abbrev Input (m : ℕ) := Convexity.StdSimplex ℝ (Fin (m + 1))

/-- Normalize nonnegative weights; use the first point mass when every weight is zero. -/
noncomputable def normalize {m : ℕ} (w : Fin (m + 1) → ℝ≥0) : Input m := by
  classical
  let s : ℝ := ∑ i, (w i : ℝ)
  exact if hs : s = 0 then .single 0 else
    { weights := Finsupp.equivFunOnFinite.symm (fun i => (w i : ℝ) / s)
      nonneg := fun i => by
        simpa using div_nonneg (w i).coe_nonneg (Finset.sum_nonneg fun j _ => (w j).coe_nonneg)
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div]
        exact div_self hs }

/-- Conditional response law with the specified nonnegative Lebesgue density. -/
noncomputable def responseLaw {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (i : Fin (m + 1)) : Measure (Response d) :=
  volume.withDensity (fun y => (f i y : ℝ≥0∞))

/-- The output law obtained by mixing conditional response laws using the input weights. -/
noncomputable def mixtureLaw {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) : Measure (Response d) :=
  ∑ i, ENNReal.ofReal (p.weights i) • responseLaw f i

/-- The posterior; on the zero-mixture-density set it is the first point mass. -/
noncomputable def posterior {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) (y : Response d) : Input m :=
  normalize (fun i => Real.toNNReal (p.weights i) * f i y)

/-- Expected negative log classifier probability under dose `i`; it may be infinite. -/
noncomputable def logLoss {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (Q : Response d → Input m) (i : Fin (m + 1)) : ℝ≥0∞ :=
  ∫⁻ y, (-ENNReal.log (ENNReal.ofReal ((Q y).weights i))).toENNReal ∂responseLaw f i

/-- The variational objective in nats, `J(p, Q) = -∑ᵢ pᵢ ln pᵢ - ∑ᵢ pᵢ Lᵢ(Q)`, where
`Lᵢ(Q) ∈ [0, ∞]` is the log loss of `Q` under dose `i` (`logLoss`). The first sum is real and the
second lies in `[0, ∞]` with `0 · ∞ = 0`, so a zero input weight annihilates an infinite loss and
`J` takes values in `[-∞, ∞)`. -/
noncomputable def objective {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) (Q : Response d → Input m) : EReal :=
  ((∑ i, Real.negMulLog (p.weights i)) : ℝ) -
    ((∑ i, ENNReal.ofReal (p.weights i) * logLoss f Q i) : ℝ≥0∞).toEReal

/-- Mutual information in nats, using Mathlib's KL divergence for each conditional law. -/
noncomputable def information {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (p.weights i) * klDiv (responseLaw f i) (mixtureLaw f p)

/-- Capacity over the full input simplex; attainment and finiteness are conclusions below. -/
noncomputable def capacity {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : Input m, information f p

/-- The log score `Dᵢ(Q) = ∫ fᵢ(y) ln Qᵢ(y) dy` of `Q` under dose `i`, with the natural
logarithm (Eq. (17) of Jetka et al. (2019), in nats rather than bits). The integral is a
Bochner integral, which is `0` when the integrand is not integrable, and `ln 0` is taken as
`0`. -/
noncomputable def logScore {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (Q : Response d → Input m) (i : Fin (m + 1)) : ℝ :=
  ∫ y, (f i y : ℝ) * Real.log ((Q y).weights i)

/-- Exponentiated extended log scores: infinite loss gives zero weight. If all losses are
infinite, `normalize` selects a point mass, which also maximizes the identically `-∞` objective. -/
noncomputable def inputUpdate {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (Q : Response d → Input m) : Input m :=
  normalize (fun i => (EReal.exp (-(logLoss f Q i).toEReal)).toNNReal)

/-- Alternating posterior and input maximization, with exact response-law integrals. -/
noncomputable def inputs {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p₀ : Input m) : ℕ → Input m
  | 0 => p₀
  | k + 1 => inputUpdate f (posterior f (inputs f p₀ k))

/-- The capacity estimate `∑ᵢ pᵢ (Dᵢ(q) - ln pᵢ)` in nats, where `q` is the posterior at `p`
(`posterior`) and `Dᵢ` the log score (`logScore`), as in Eq. (21) of Jetka et al. (2019);
`ln 0` is taken as `0`. -/
noncomputable def estimate {m d : ℕ} (f : Fin (m + 1) → Response d → ℝ≥0)
    (p : Input m) : ℝ :=
  ∑ i, p.weights i * (logScore f (posterior f p) i - Real.log (p.weights i))

/-- Empirical log score from cells measured at one dose; zero classifier probabilities
retain their negative-infinite contribution. Its real sample-average formula requires `n > 0`. -/
noncomputable def empiricalLogScore {m d n : ℕ} (cells : Fin n → Response d)
    (Q : Response d → Input m) (i : Fin (m + 1)) : EReal :=
  -(((∑ t, (-ENNReal.log (ENNReal.ofReal ((Q (cells t)).weights i))).toENNReal) /
    (n : ℝ≥0∞)).toEReal)

/-- Multinomial logistic probabilities with dose-specific intercepts and linear slopes. -/
noncomputable def logistic {m d : ℕ} (α : Fin (m + 1) → ℝ)
    (β : Fin (m + 1) → Fin d → ℝ) (y : Response d) : Input m :=
  normalize (fun i => ⟨Real.exp (α i + ∑ j, β i j * y j), (Real.exp_pos _).le⟩)

/-- The intercept corrected from the old prior `p` to the new prior `q`, relative to the last
dose: `αᵢ + ln(p_last / pᵢ) - ln(q_last / qᵢ)`, as in Eq. (26) of Jetka et al. (2019). Division
by `0` is `0` and `ln 0` is `0`; at the last dose the value is `α_last`. -/
noncomputable def correctedIntercept {m : ℕ} (p q : Input m)
    (α : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  α i + Real.log (p.weights (Fin.last m) / p.weights i) -
    Real.log (q.weights (Fin.last m) / q.weights i)

/-- **Blahut–Arimoto capacity for continuous multivariate signaling responses.**
For a nonempty finite dose alphabet and measurable normalized nonnegative densities on `ℝ^d`,
capacity in nats is attained on the full simplex and is the double maximum of `objective`.
Its exponential is interpreted as the number of distinguishable input levels.
The posterior and exponentiated expected log scores give the partial maximizers. From every
strictly positive input, the exact estimates converge to capacity and the inputs converge to
an attaining distribution. No finiteness of differential entropy is assumed.

`objective` uses extended losses rather than the totalized value `Real.log 0`. The softmax
formula with real `D_i` applies when all log losses are finite; infinite losses instead give
zero weights, with an arbitrary maximizer if every loss is infinite. Posterior values on the
zero-mixture set have no effect on the integrals. Measurability and density normalization make
the response laws probability measures; integrability needed for real formulas is a conclusion.

Empirical cell averages describe estimation, without replacing exact integrals in convergence.
Under an exact multinomial-logistic posterior at a positive prior, changing to any other positive
prior needs only the stated baseline-dose intercept correction, retaining the fitted slopes.

Source: T. Jetka, K. Nienałtowski, T. Winarski, S. Błoński and M. Komorowski,
"Information-theoretic analysis of multivariate single-cell signaling responses",
PLoS Computational Biology (2019), Methods Eqs. 3–4, 11–21, 10 and 26;
S1 Text Lemmas 1, 2, 4 and 6; Box 1. https://doi.org/10.1371/journal.pcbi.1007132. -/
public theorem_wanted capacity_alternating_maximization {m d : ℕ}
    (f : Fin (m + 1) → Response d → ℝ≥0)
    (hf : ∀ i, Measurable (f i))
    (hnormalized : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1) :
    (∀ p : Input m,
      (∀ i, Measurable (fun y => (posterior f p y).weights i)) ∧
      objective f p (posterior f p) = (information f p).toEReal ∧
      (∀ Q : Response d → Input m,
        (∀ i, Measurable (fun y => (Q y).weights i)) →
        objective f p Q ≤ objective f p (posterior f p)) ∧
      (∀ y : Response d, 0 < ∑ r, p.weights r * (f r y : ℝ) →
        ∀ i, (posterior f p y).weights i =
          p.weights i * (f i y : ℝ) / (∑ r, p.weights r * (f r y : ℝ))) ∧
      (∀ i, 0 < p.weights i →
        logLoss f (posterior f p) i ≠ ∞ ∧
        (∀ᵐ y ∂responseLaw f i, 0 < (posterior f p y).weights i) ∧
        Integrable (fun y => (f i y : ℝ) * Real.log ((posterior f p y).weights i)) ∧
        Integrable (fun y => (f i y : ℝ) *
          Real.log ((posterior f p y).weights i / p.weights i))) ∧
      (information f p).toEReal =
        ((∑ i, if p.weights i = 0 then 0 else
          p.weights i * ∫ y, (f i y : ℝ) *
            Real.log ((posterior f p y).weights i / p.weights i)) : ℝ)) ∧
    (∀ Q : Response d → Input m,
      (∀ i, Measurable (fun y => (Q y).weights i)) →
      (∀ p : Input m, objective f p Q ≤ objective f (inputUpdate f Q) Q) ∧
      (∀ i, logLoss f Q i ≠ ∞ →
        (∀ᵐ y ∂responseLaw f i, 0 < (Q y).weights i) ∧
        Integrable (fun y => (f i y : ℝ) * Real.log ((Q y).weights i)) ∧
        logScore f Q i = -(logLoss f Q i).toReal) ∧
      ((∀ i, logLoss f Q i ≠ ∞) → ∀ i,
        (inputUpdate f Q).weights i =
          Real.exp (logScore f Q i) / (∑ r, Real.exp (logScore f Q r)))) ∧
    (∃ c : ℝ,
      (capacity f).toEReal = c ∧
      (∃ p : Input m, (information f p).toEReal = c) ∧
      (∀ p : Input m, ∀ Q : Response d → Input m,
        (∀ i, Measurable (fun y => (Q y).weights i)) → objective f p Q ≤ c) ∧
      (∀ p₀ : Input m, (∀ i, 0 < p₀.weights i) →
        (∀ k i, 0 < (inputs f p₀ k).weights i) ∧
        (∀ k, (estimate f (inputs f p₀ k) : EReal) =
          objective f (inputs f p₀ k) (posterior f (inputs f p₀ k))) ∧
        Filter.Tendsto (fun k => estimate f (inputs f p₀ k)) Filter.atTop (𝓝 c) ∧
        ∃ pLimit : Input m, (information f pLimit).toEReal = c ∧
          Filter.Tendsto (fun k i => (inputs f p₀ k).weights i) Filter.atTop
            (𝓝 (fun i => pLimit.weights i)))) ∧
    (∀ (n : ℕ) (cells : Fin n → Response d) (Q : Response d → Input m)
        (i : Fin (m + 1)), 0 < n → (∀ t, 0 < (Q (cells t)).weights i) →
      empiricalLogScore cells Q i = ((∑ t, Real.log ((Q (cells t)).weights i)) / n : ℝ)) ∧
    (∀ (p q : Input m) (α : Fin (m + 1) → ℝ) (β : Fin (m + 1) → Fin d → ℝ),
      (∀ i, 0 < p.weights i) → (∀ i, 0 < q.weights i) →
      (∀ᵐ y ∂mixtureLaw f p, posterior f p y = logistic α β y) →
      (∀ᵐ y ∂mixtureLaw f q,
        posterior f q y = logistic (correctedIntercept p q α) β y))

end WantedExt.Biology.BlahutArimotoContinuousOutputsWanted
