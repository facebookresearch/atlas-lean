/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Analysis.Convex.FenchelMoreau
public import MathlibExt.Analysis.Convex.Subdifferential

/-!
# Regularized M-estimation in the proportional regime

`Model` describes the experiments. Assumption 1 asks for a witness of `Model.Summaries`;
`Model.AssumptionTwo` tests the resulting `L` and `F`. The objective in `IsScalarObjective`
uses the model's `δ` and `lam` and these same summaries. It has extended real values so that
limits on the axes need not be finite.

For a finite convex `ω` use `MetaMathlibExt.convexSubdifferential (fun x ↦ (ω x : EReal))`.
We work in the continuous dual: the vector `s` corresponds isometrically to
`InnerProductSpace.toDual ℝ _ s`. Evaluating `MathlibExt.Analysis.Convex.FenchelMoreau.fenchelConj`
on the same extended-real lift and this functional gives the conjugate at `s`.

## References

* [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
  M-estimators in High-dimensions* (§§2.1–3.2, pp. 5–7)][thrampoulidis2016precise].
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open MetaMathlibExt

namespace RegularizedMEstimation

local notation "V " d:arg => EuclideanSpace ℝ (Fin d)

/-- The Moreau envelope of `ω` at `u` with positive parameter `τ` has value `e` when
`e` is the attained minimum of `‖u - v‖² / (2τ) + ω(v)` over all `v`. This relation assigns
no value when there is no minimizer.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§2.1, p. 5, for convex functions)][thrampoulidis2016precise]. -/
def IsMoreauValue {d : ℕ} (ω : V d → ℝ) (u : V d) (τ e : ℝ) : Prop :=
  0 < τ ∧ IsLeast (range fun v ↦ ‖u - v‖ ^ 2 / (2 * τ) + ω v) e

/-- A sequence of experiments with positive dimensions `n` and `m n`, ratio `m n / n`
tending to `δ > 0`, and fixed weight `lam > 0`. In the joint probability law of `(A, x₀, z)`,
the design has independent centered Gaussian entries of variance `1/n` and is independent
of the pair `(x₀, z)`. The signal and noise may depend on one another. Each coordinate of
either vector has the same law across the dimensions in which it occurs; the coordinates
need not be independent.

This reads the two design independence clauses in §2.2 jointly: the comparison in (56)
uses both vectors in the same function held fixed in (55a). The signal law may have atoms,
as in the sparse example on p. 6; the source's use of density includes Dirac masses.

Loss and regularizer are finite (hence proper), continuous and convex. The loss acts on
residuals in `m n` dimensions and attains minimum zero. For each `c > 0` there is a `C > 0`
independent of `n` such that all loss subgradients at points of norm at most `c √n` have
norm at most `C √n`. This takes the loss dimension from the residual in (2) and reads the
normalization uniformly in `n`.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§2.2, pp. 5–6, (2); §§6.2–6.3, pp. 25–27, (55a) and (56);
§B.4, p. 44, after (79))][thrampoulidis2016precise]. -/
structure Model where
  /-- Number of measurements at each signal dimension (§2.2, p. 5). -/
  m : ℕ+ → ℕ+
  /-- Positive limiting ratio of measurement count to signal dimension (§2.2, p. 5). -/
  δ : ℝ
  δ_pos : 0 < δ
  ratio : Tendsto (fun n : ℕ+ ↦ (m n : ℝ) / n) atTop (𝓝 δ)
  /-- Fixed positive regularization weight in (2) (§2.2, p. 6). -/
  lam : ℝ
  lam_pos : 0 < lam
  /-- Joint law of the design, signal and noise at each size (§2.2, pp. 5–6). -/
  law : (n : ℕ+) → Measure (Matrix (Fin (m n)) (Fin n) ℝ × V n × V (m n))
  prob : ∀ n, IsProbabilityMeasure (law n)
  entries : ∀ n, iIndepFun (fun ij : Fin (m n) × Fin n ↦ fun p ↦ p.1 ij.1 ij.2) (law n)
  gaussian : ∀ n i j, (law n).map (fun p ↦ p.1 i j) = gaussianReal 0 (1 / (n : NNReal))
  design_indep : ∀ n, IndepFun Prod.fst Prod.snd (law n)
  signal_marginals : ∃ μ : ℕ → Measure ℝ, ∀ (n : ℕ+) (i : Fin n),
    (law n).map (fun p ↦ p.2.1 i) = μ i
  noise_marginals : ∃ ν : ℕ → Measure ℝ, ∀ n (i : Fin (m n)),
    (law n).map (fun p ↦ p.2.2 i) = ν i
  /-- Continuous convex regularizer on the signal space (§2.2, p. 6). -/
  f : (n : ℕ+) → V n → ℝ
  /-- Continuous convex loss on the residual space, with minimum zero (§2.2, p. 6). -/
  loss : (n : ℕ+) → V (m n) → ℝ
  f_cont : ∀ n, Continuous (f n)
  f_convex : ∀ n, ConvexOn ℝ univ (f n)
  loss_cont : ∀ n, Continuous (loss n)
  loss_convex : ∀ n, ConvexOn ℝ univ (loss n)
  loss_min : ∀ n, IsLeast (range (loss n)) 0
  normalized : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ n (v : V (m n)),
    ‖v‖ ≤ c * Real.sqrt n →
      ∀ s ∈ convexSubdifferential (fun x ↦ (loss n x : EReal)) v, ‖s‖ ≤ C * Real.sqrt n

/-- Observations for a realized design `A`, signal `x₀` and noise `z` are `A x₀ + z`.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§2.2, p. 6, before (2))][thrampoulidis2016precise]. -/
def observation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : V n) (z : V m) : V m :=
  A.toEuclideanLin x₀ + z

/-- For one realization `(A, x₀, z)` at size `n`, `xHat` is any global minimizer of the loss
of the residual `A x₀ + z - A x` plus `lam` times the regularizer at `x`.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§§2.1–2.2, pp. 5–6, (2))][thrampoulidis2016precise]. -/
def Model.IsEstimator (M : Model) (n : ℕ+) (A : Matrix (Fin (M.m n)) (Fin n) ℝ)
    (x₀ : V n) (z : V (M.m n)) (xHat : V n) : Prop :=
  IsMinOn (fun x ↦ M.loss n (observation A x₀ z - A.toEuclideanLin x) + M.lam * M.f n x)
    univ xHat

/-- Squared Euclidean distance from the estimate to the signal, divided by the positive
signal dimension `n`.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§2.2, p. 6, after (2))][thrampoulidis2016precise]. -/
def squaredError {n : ℕ+} (xHat x₀ : V n) : ℝ := ‖xHat - x₀‖ ^ 2 / n

/-- The law of `((x₀, z), (g, h))` for the summary limits: retain the signal and noise
jointly and take the two standard Gaussian vectors of dimensions `m n` and `n` independently
of that pair and of each other. This uses the product interpretation of footnote 5.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§2.1, p. 5 and §3.1, footnote 5, p. 6)][thrampoulidis2016precise]. -/
def Model.auxiliaryLaw (M : Model) (n : ℕ+) : Measure ((V n × V (M.m n)) × V (M.m n) × V n) :=
  ((M.law n).map Prod.snd).prod ((stdGaussian (V (M.m n))).prod (stdGaussian (V n)))

/-- Witnesses to Assumption 1. Two fixed functions `L` and `F` are jointly continuous in
`(c, τ)` for positive `τ`. At every such pair, the loss envelope at `c g + z` minus the loss
at `z`, divided by `m n`, converges in probability to `L c τ`; the regularizer envelope at
`c h + x₀` minus the regularizer at `x₀`, divided by `n`, converges in probability to `F c τ`.
Each limit asks for probability tending to one of an attained value within each positive
tolerance after centering and scaling. In addition, either one positive bound on `‖z‖ / √m`
holds with probability tending to one, or at each size one finite bound covers all loss
subgradients everywhere. Only the restrictions of `L` and `F` to positive `τ` matter.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§3.1, Assumption 1 and footnote 5, p. 6)][thrampoulidis2016precise]. -/
structure Model.Summaries (M : Model) where
  /-- Limit in probability for the centered loss envelope per measurement (§3.1, p. 6). -/
  L : ℝ → ℝ → ℝ
  /-- Limit in probability for the centered penalty envelope per signal coordinate (§3.1, p. 6). -/
  F : ℝ → ℝ → ℝ
  loss_cont : ContinuousOn (Function.uncurry L) (univ ×ˢ Ioi 0)
  reg_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ Ioi 0)
  loss_limit : ∀ c τ : ℝ, 0 < τ → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ M.auxiliaryLaw n {p | ∃ e,
      IsMoreauValue (M.loss n) (c • p.2.1 + p.1.2) τ e ∧
        |(e - M.loss n p.1.2) / M.m n - L c τ| ≤ ε}) atTop (𝓝 1)
  reg_limit : ∀ c τ : ℝ, 0 < τ → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ M.auxiliaryLaw n {p | ∃ e,
      IsMoreauValue (M.f n) (c • p.2.2 + p.1.1) τ e ∧
        |(e - M.f n p.1.1) / n - F c τ| ≤ ε}) atTop (𝓝 1)
  growth : (∃ C : ℝ, 0 < C ∧
      Tendsto (fun n ↦ M.law n {p | ‖p.2.2‖ / Real.sqrt (M.m n) ≤ C}) atTop (𝓝 1)) ∨
    ∀ n, ∃ B : ℝ, ∀ v, ∀ s ∈ convexSubdifferential (fun x ↦ (M.loss n x : EReal)) v, ‖s‖ ≤ B

/-- Assumption 2 for the proposed summaries. As `τ` decreases to zero, `F τ τ` and `L 0 τ`
tend to zero, every `L α τ` has a limit below positive infinity, and the left derivatives
of `L 0` exist for all sufficiently small positive `τ` and tend to a finite nonpositive
number. For each positive `τ`, the gap `c² / (2τ) - F c τ` tends to positive infinity as
`c` tends to positive infinity.

The loss at the noise divided by `m n` converges in probability to some nonnegative `L₀`,
possibly positive infinity (then every positive threshold is exceeded with probability
tending to one). For each real `c`, `-L c τ` is bounded above by `L₀` for positive `τ` and
tends to it at positive infinity. If `L₀` is infinite, `L c τ / τ` must also tend to zero there.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§3.2, Assumption 2 and notation, p. 7)][thrampoulidis2016precise]. -/
def Model.AssumptionTwo (M : Model) (L F : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun τ ↦ F τ τ) (𝓝[>] 0) (𝓝 0) ∧
  (∀ τ : ℝ, 0 < τ → Tendsto (fun c ↦ c ^ 2 / (2 * τ) - F c τ) atTop atTop) ∧
  (∀ α, ∃ b : EReal, b < ⊤ ∧ Tendsto (fun τ ↦ (L α τ : EReal)) (𝓝[>] 0) (𝓝 b)) ∧
  Tendsto (L 0) (𝓝[>] 0) (𝓝 0) ∧
  (∃ d : ℝ → ℝ, (∀ᶠ τ in 𝓝[>] 0, HasDerivWithinAt (L 0) (d τ) (Iic τ) τ) ∧
    ∃ a : ℝ, a ≤ 0 ∧ Tendsto d (𝓝[>] 0) (𝓝 a)) ∧
  ∃ L₀ : EReal, 0 ≤ L₀ ∧
    (L₀ ≠ ⊤ → ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      M.law n {p | ε < |M.loss n p.2.2 / M.m n - L₀.toReal|}) atTop (𝓝 0)) ∧
    (L₀ = ⊤ → ∀ b : ℝ, 0 < b → Tendsto (fun n ↦
      M.law n {p | b < M.loss n p.2.2 / M.m n}) atTop (𝓝 1)) ∧
    (∀ c, Tendsto (fun τ ↦ (-L c τ : EReal)) atTop (𝓝 L₀)) ∧
    (∀ c τ, 0 < τ → (-L c τ : EReal) ≤ L₀) ∧
    (L₀ = ⊤ → ∀ c, Tendsto (fun τ ↦ L c τ / τ) atTop (𝓝 0))

/-- The aspect ratio `δ` and weight `lam` are positive. For summaries `L, F`, `D` has
interior value `β t / 2 + δ L(α, t/β) - α u / 2 - α β² / (2u) + lam F(α β/u, α lam/u)`
for positive `α, t, β, u`. With `t, u` positive, each zero radius takes the right limit in
that radius with the other fixed and nonnegative. Both conditions apply at the corner.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§2.2, pp. 5–6; §3.2, (3) and remark (iii), p. 7)][thrampoulidis2016precise]. -/
def IsScalarObjective (δ lam : ℝ) (L F : ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ → ℝ → EReal) : Prop :=
  0 < δ ∧ 0 < lam ∧ ∀ t u : ℝ, 0 < t → 0 < u →
    (∀ α β : ℝ, 0 < α → 0 < β → D α t β u =
      ((β * t / 2 + δ * L α (t / β) - α * u / 2 - α * β ^ 2 / (2 * u) +
        lam * F (α * β / u) (α * lam / u) : ℝ) : EReal)) ∧
    (∀ β, 0 ≤ β → Tendsto (fun α ↦ D α t β u) (𝓝[>] 0) (𝓝 (D 0 t β u))) ∧
    (∀ α, 0 ≤ α → Tendsto (fun β ↦ D α t β u) (𝓝[>] 0) (𝓝 (D α t 0 u)))

/-- Scalar performance value for `D`: minimize in the sense of infimum over `α ≥ 0, t > 0`
after taking the supremum over `β ≥ 0, u > 0`. No extremum need be attained.

Source: [C. Thrampoulidis, E. Abbasi and B. Hassibi, *Precise Error Analysis of Regularized
M-estimators in High-dimensions*
(§3.2, (3), p. 7)][thrampoulidis2016precise]. -/
def scalarPerformance (D : ℝ → ℝ → ℝ → ℝ → EReal) : EReal :=
  ⨅ α ≥ 0, ⨅ t > 0, ⨆ β ≥ 0, ⨆ u > 0, D α t β u

end RegularizedMEstimation
