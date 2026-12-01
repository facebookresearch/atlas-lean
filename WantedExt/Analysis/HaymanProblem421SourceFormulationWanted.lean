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

private theorem autocorrelation_at_last_lag
    (n : ℕ) (a : Fin (n + 1) → ℝ) :
    autocorrelation n n a =
      a ⟨n, Nat.lt_succ_self n⟩ * a ⟨0, Nat.zero_lt_succ n⟩ := by
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hfilter :
      Finset.univ.filter (fun j : Fin (n + 1) => n ≤ j.val) = {last} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      apply Fin.ext
      dsimp [last]
      omega
    · intro hj
      subst j
      exact Nat.le_refl n
  rw [autocorrelation, hfilter]
  simp [last]

/-- For a nontrivial sign sequence, the autocorrelation energy is at least one. -/
theorem one_le_autocorrelationEnergy
    (n : ℕ) (hn : 0 < n) (a : Fin (n + 1) → ℝ) (ha : IsSignSequence n a) :
    1 ≤ autocorrelationEnergy n a := by
  have hnmem : n ∈ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc, le_refl, and_true]
    omega
  have hlastSquare : (a ⟨n, Nat.lt_succ_self n⟩) ^ 2 = (1 : ℝ) := by
    rcases ha ⟨n, Nat.lt_succ_self n⟩ with hlast | hlast
    · rw [hlast]
      norm_num
    · rw [hlast]
      norm_num
  have hfirstSquare : (a ⟨0, Nat.zero_lt_succ n⟩) ^ 2 = (1 : ℝ) := by
    rcases ha ⟨0, Nat.zero_lt_succ n⟩ with hfirst | hfirst
    · rw [hfirst]
      norm_num
    · rw [hfirst]
      norm_num
  have hterm : |autocorrelation n n a| ^ 2 = (1 : ℝ) := by
    rw [autocorrelation_at_last_lag]
    rw [sq_abs, mul_pow, hlastSquare, hfirstSquare, one_mul]
  have hsingle :
      |autocorrelation n n a| ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, |autocorrelation n k a| ^ 2 := by
    exact Finset.single_le_sum (fun k _ => sq_nonneg |autocorrelation n k a|) hnmem
  rw [hterm] at hsingle
  exact hsingle

/-- Positivity needed to interpret the merit-factor quotient without a zero-denominator edge
case. -/
theorem autocorrelationEnergy_pos
    (n : ℕ) (hn : 0 < n) (a : Fin (n + 1) → ℝ) (ha : IsSignSequence n a) :
    0 < autocorrelationEnergy n a :=
  lt_of_lt_of_le (by norm_num) (one_le_autocorrelationEnergy n hn a ha)

/-- The source's uniform positive energy gap is equivalent, with no loss, to
uniform boundedness of the standard binary aperiodic merit factor. -/
theorem uniformAutocorrelationGap_iff_uniformMeritFactorBound :
    (∃ A : ℝ, 0 < A ∧ UniformAutocorrelationGap A) ↔ UniformMeritFactorBound := by
  constructor
  · rintro ⟨A, hA, hgap⟩
    refine ⟨2 / A, by positivity, ?_⟩
    intro n hn a ha
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnOne : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hEgap : A * (n : ℝ) ^ 2 < autocorrelationEnergy n a :=
      hgap n hn a ha
    have hEpos : 0 < autocorrelationEnergy n a := by
      have : 0 < A * (n : ℝ) ^ 2 := mul_pos hA (sq_pos_of_pos hnR)
      exact lt_trans this hEgap
    have hlength : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 2 := by
      push_cast
      nlinarith
    unfold aperiodicMeritFactor
    apply (div_le_iff₀ (mul_pos (by norm_num) hEpos)).2
    rw [show (2 / A) * (2 * autocorrelationEnergy n a) =
        (4 * autocorrelationEnergy n a) / A by ring]
    apply (le_div_iff₀ hA).2
    calc
      (((n + 1 : ℕ) : ℝ) ^ 2) * A ≤
          (4 * (n : ℝ) ^ 2) * A := mul_le_mul_of_nonneg_right hlength (le_of_lt hA)
      _ ≤ 4 * autocorrelationEnergy n a := le_of_lt (by nlinarith)
  · rintro ⟨M, hM, hbound⟩
    refine ⟨1 / (4 * M), by positivity, ?_⟩
    intro n hn a ha
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hEpos : 0 < autocorrelationEnergy n a :=
      autocorrelationEnergy_pos n hn a ha
    have hquot := hbound n hn a ha
    unfold aperiodicMeritFactor at hquot
    have hcross : (((n + 1 : ℕ) : ℝ) ^ 2) ≤
        M * (2 * autocorrelationEnergy n a) :=
      (div_le_iff₀ (mul_pos (by norm_num) hEpos)).1 hquot
    unfold AutocorrelationLowerBound
    rw [show (1 / (4 * M)) * (n : ℝ) ^ 2 =
        ((n : ℝ) ^ 2) / (4 * M) by ring]
    apply (div_lt_iff₀ (mul_pos (by norm_num) hM)).2
    push_cast at hcross
    nlinarith [sq_nonneg ((n : ℝ) + 1)]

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
Resolved false: Statement is exists A>0 with UniformAutocorrelationGap A and
UniformMeritFactorBound and two ancillary clauses; the first conjunct fails for every A>0 by the
same Parseval argument as Keogh, so the whole statement is false (Turyn's bounded merit factor
is also refuted). The replayed Lean theorem (signs with max |P| <= (1+eta) sqrt N for all large
N) gives sum_{k>=1} b_k^2 <= ((1+eta)^2-1) N^2/2, so UniformAutocorrelationGap A fails for every
A>0 and the conjunction is false. The statement-to-paper match for the Littlewood challenge was
checked here (it is a plain existence statement). Note: an unendorsed 2025 arXiv preprint (el
Abdalaoui) claims the opposite, but the two-kernel replay of an explicit Lean statement
outweighs it. This records only the registered targets as externally resolved. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. Source: OpenAI, "Asymptotically minimal maxima of real
Littlewood polynomials" (Sep 23 2026); see also "Ultraflat real Littlewood polynomials" (Oct 5
2026),
https://github.com/openai/math/blob/main/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/AsymptoticallyMinimalLittlewood.json (solution module
OAI.Analysis.Littlewood.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv.
Moved from `OpenConjectures/Analysis/HaymanProblem421SourceFormulation`.
-/
public theorem_wanted statement_refuted : ¬ statement

end MathlibExt.Analysis.HaymanProblem421SourceFormulationWanted
