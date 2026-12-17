/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped BigOperators Interval

namespace MathlibExt.Analysis.HaymanProblem421SourceFormulationWanted

/-- The coefficients indexed from `0` through `n` are all real signs. -/
def IsSignSequence (n : ℕ) (a : Fin (n + 1) → ℝ) : Prop :=
  ∀ j, a j = 1 ∨ a j = -1

/-- The lag-`k` aperiodic autocorrelation `∑_{j=k}^n a_j a_{j-k}`. -/
def autocorrelation (n k : ℕ) (a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => k ≤ j.val),
    a j * a ⟨j.val - k, lt_of_le_of_lt (Nat.sub_le j.val k) j.isLt⟩

/-- The sum of the squares of all nonzero-lag aperiodic autocorrelations. -/
def autocorrelationEnergy (n : ℕ) (a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, |autocorrelation n k a| ^ 2

/-- The polynomial `a₀ + a₁ z + ⋯ + aₙ zⁿ`, evaluated at `z`. -/
def signPolynomial (n : ℕ) (a : Fin (n + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin (n + 1), (a j : ℂ) * z ^ j.val

/-- The pointwise autocorrelation inequality appearing in the question. -/
def AutocorrelationLowerBound (A : ℝ) (n : ℕ) (a : Fin (n + 1) → ℝ) : Prop :=
  autocorrelationEnergy n a > A * (n : ℝ) ^ 2

/-- A fixed constant gives the autocorrelation gap at every positive `n`. -/
def UniformAutocorrelationGap (A : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : Fin (n + 1) → ℝ, IsSignSequence n a →
    AutocorrelationLowerBound A n a

/-- The standard aperiodic merit factor for the binary sequence of length `n + 1`. -/
noncomputable def aperiodicMeritFactor (n : ℕ) (a : Fin (n + 1) → ℝ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) ^ 2) / (2 * autocorrelationEnergy n a)

/-- Binary aperiodic merit factors have one positive upper bound, independent of length. -/
def UniformMeritFactorBound : Prop :=
  ∃ M : ℝ, 0 < M ∧
    ∀ n : ℕ, 0 < n → ∀ a : Fin (n + 1) → ℝ, IsSignSequence n a →
      aperiodicMeritFactor n a ≤ M

/-- The unit-circle identity, with the corrected constant term `n + 1`. -/
def BoundaryEnergyIdentity : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : Fin (n + 1) → ℝ, IsSignSequence n a → ∀ θ : ℝ,
    ‖signPolynomial n a (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
      (n : ℝ) + 1 +
        2 * ∑ k ∈ Finset.Icc 1 n,
          autocorrelation n k a * Real.cos ((k : ℝ) * θ)

/-- The normalized fourth moment of the sign polynomial on the unit circle. -/
noncomputable def normalizedFourthMoment (n : ℕ) (a : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖signPolynomial n a (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 4

/-- The stated fourth-moment bound, uniformly over positive `n` and sign coefficients. -/
def UniformFourthMomentBound (A : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : Fin (n + 1) → ℝ, IsSignSequence n a →
    normalizedFourthMoment n a ≥ (n : ℝ) ^ 2 * (1 + A)

/-- Problem 4.21: the uniform positive autocorrelation gap, its equivalent
bounded-merit-factor characterization, the corrected boundary identity, and the
stated implication for fourth moments. The source attributes the problem to
F. R. Keogh. -/
def statement : Prop :=
  ∃ A : ℝ, 0 < A ∧
      UniformAutocorrelationGap A ∧
      UniformMeritFactorBound ∧
      BoundaryEnergyIdentity ∧
      (UniformAutocorrelationGap A → UniformFourthMomentBound A)

/--
The negation of `statement`, as a statement: for no `A > 0` do the uniform autocorrelation gap with
constant `A`, the uniform merit-factor bound, the boundary energy identity and the implication from
the gap to the fourth-moment bound all hold.

The unrefereed preprints OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials"
(2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf,
and OpenAI, "Ultraflat real Littlewood polynomials" (2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf,
claim, for every `η > 0` and every large `N`, a polynomial with `N` coefficients `±1` whose maximum
modulus on the unit circle is at most `(1 + η) √N`. The first of them (23 September 2026, abstract
and Corollary 8.1, p. 22) states that "the largest binary merit factor at length N tends to infinity
through all integer lengths, disproving Turyn's conjecture". The unrefereed preprint E. H. el
Abdalaoui, "A generalization of Littlewood's L^α flat theorem, α > 0", arXiv:2509.04212 (2025),
https://arxiv.org/abs/2509.04212, claims the opposite: it claims to confirm Erdős's conjecture that,
for some `c > 0`, every polynomial of large degree `n` with coefficients `±1` has maximum modulus
greater than `(1 + c) √n` on the unit circle, and it states (p. 3) that "there is a positive
constant `d` such that for any polynomial `P` from type (1) we have `‖P‖₄ ≥ (1+d)`", its type (1)
being the normalized polynomials `n ^ (-1/2) ∑_{m=1}^{n} ε_m z ^ m` with `ε_m = ±1`.
-/
public theorem_wanted statement_refuted : ¬ statement

end MathlibExt.Analysis.HaymanProblem421SourceFormulationWanted
