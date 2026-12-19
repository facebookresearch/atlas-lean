/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.MarkovAutocorrelation
public import MathlibExt.Combinatorics.Words.MarkovPatternCounts.Renewal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite-word laws and the stationary correction to pattern returns -/

open PowerSeries Matrix
open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments

@[expose] public section

namespace MathlibExt.Combinatorics.Words.MarkovPatternCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A complete match at offset `i`, not a partially defined comparison past the end.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Definition 1 and §3.1. -/
def matchAt {m n : ℕ} (H : Fin m → V) (w : Fin n → V) (i : ℕ) : Prop :=
  i + m ≤ n ∧ ∀ j : Fin m, ∀ hj : i + j < n, w ⟨i + j, hj⟩ = H j

/-- The probability of a finite-word event is the sum of its stationary Markov word weights.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), §2 and §3.2. -/
noncomputable def wordMass (π : V → ℝ) (P : V → V → ℝ) {n : ℕ}
    (E : (Fin n → V) → Prop) : ℝ := by
  classical
  exact ∑ w : Fin n → V, if E w then markovProb π P w else 0

/-- The series for exactly `r` occurrences, counting distinct starting offsets even if they overlap.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), before Eq. (5). -/
noncomputable def countSeries {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => wordMass π P (fun w : Fin n → V => occurrences H w = r)

/-- The first occurrence ends at length `n` exactly when the suffix matches and the count is one.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Definition 3(ii). -/
noncomputable def firstEndSeries {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) : PowerSeries ℝ :=
  PowerSeries.mk fun n => wordMass π P (fun w : Fin n → V =>
    occurrences H w = 1 ∧ matchAt H w (n - (m + 1)))

/-- Conditional on an initial copy, the first next copy ends `n` letters later.
The coefficient is zero at `n=0`. The match at offset `n` may overlap the initial copy.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Definition 3(iii). -/
noncomputable def gapSeries {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n = 0 then 0 else
    wordMass π P (fun w : Fin (m + 1 + n) → V =>
      matchAt H w 0 ∧ matchAt H w n ∧ occurrences H w = 2) / markovProb π P H

/-- Conditional on an initial copy, no next occurrence has ended in the next `n` letters.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Definition 3(ii), Eq. (30). -/
noncomputable def gapSurvivalSeries {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) : PowerSeries ℝ :=
  PowerSeries.mk fun n => wordMass π P (fun w : Fin (m + 1 + n) → V =>
    matchAt H w 0 ∧ occurrences H w = 1) / markovProb π P H

/-- The stationary projection has the stationary distribution as each of its rows.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), §2. -/
def stationaryRows (π : V → ℝ) : Matrix V V ℝ := Matrix.of fun _ j => π j

/-- `Q` subtracts the stationary part of the transition matrix.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (12). -/
def centered (π : V → ℝ) (P : V → V → ℝ) : Matrix V V ℝ := Matrix.of P - stationaryRows π

/-- The coefficients of `Q(I-zQ)⁻¹` are `Q^(n+1)`, obtained by left multiplication
of the formal geometric inverse by `Q`.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (12). -/
theorem coeff_centered_resolvent (Q : Matrix V V ℝ) (n : ℕ) :
    coeff n (C Q * invOne (1 - X * C Q)) = Q ^ (n + 1) := by
  rw [← geom_eq_inv Q, coeff_C_mul, geom, coeff_mk, pow_succ']

/-- The normalized endpoint entry of the centered formal resolvent, from the last
letter of the fixed occurrence to the first letter of the next copy.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (12). -/
noncomputable def correction {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (centered π P ^ (n + 1)) (H (Fin.last m)) (H 0) / π (H 0)

/-- Every positive transition power splits into its stationary and centered parts.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), §3.2, derivation of Eq. (39). -/
theorem transition_pow_eq {π : V → ℝ} {P : V → V → ℝ} (h : IsStationaryChain π P) (n : ℕ) :
    (Matrix.of P) ^ (n + 1) = stationaryRows π + centered π P ^ (n + 1) := by
  let A := Matrix.of P
  let J := stationaryRows π
  let Q := centered π P
  have hrow := (Matrix.mem_rowStochastic_iff_sum.mp h.stochastic).2
  have hAJ : A * J = J := by
    ext i j
    change (∑ k, A i k * π j) = π j
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hJA : J * A = J := by
    ext i j
    exact h.stationary j
  have hJJ : J * J = J := by
    ext i j
    change (∑ k, π k * π j) = π j
    rw [← Finset.sum_mul, h.pi_sum, one_mul]
  have hQJ : Q * J = 0 := by
    change (A - J) * J = 0
    rw [sub_mul, hAJ, hJJ, sub_self]
  have hA : A = J + Q := by
    change A = J + (A - J)
    abel
  change A ^ (n + 1) = J + Q ^ (n + 1)
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using hA
  | succ n ih =>
    rw [pow_succ A (n + 1), ih, add_mul, hJA]
    have hq : Q ^ (n + 1) * J = 0 := by rw [pow_succ, mul_assoc, hQJ, mul_zero]
    rw [show Q ^ (n + 1) * A = Q ^ (n + 1) * (J + Q) from congrArg _ hA,
      mul_add, hq, zero_add, ← pow_succ]

/-- At a nonoverlapping lag of `m+1+n`, the formal return coefficient before its
length shift is the `(n+1)`-step bridge probability times the pattern's remaining transitions.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), §3.2, proof of Lemma 3.1.

This is the algebraic evaluation of the nonoverlap term, using positive powers of `P`. -/
theorem nonoverlap_coefficient {m : ℕ} {π : V → ℝ} {P : V → V → ℝ}
    (h : IsStationaryChain π P) (H : Fin (m + 1) → V) (hp : 0 < markovProb π P H) (n : ℕ) :
    coeff n (geom 1 + correction π P H) * markovProb π P H =
      ((Matrix.of P) ^ (n + 1)) (H (Fin.last m)) (H 0) *
        ∏ i : Fin m, P (H i.castSucc) (H i.succ) := by
  have hp₀ : π (H 0) ≠ 0 := by
    intro hz
    simp [markovProb, hz] at hp
  have he := congrFun (congrFun (transition_pow_eq h n) (H (Fin.last m))) (H 0)
  change ((Matrix.of P) ^ (n + 1)) (H (Fin.last m)) (H 0) =
    π (H 0) + (centered π P ^ (n + 1)) (H (Fin.last m)) (H 0) at he
  rw [map_add, geom, correction, coeff_mk, coeff_mk, one_pow, markovProb, he]
  field_simp [hp₀]

/-- When every row is the stationary distribution, the correction vanishes identically.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), after Eq. (12). -/
theorem correction_bernoulli {m : ℕ} (π : V → ℝ) (P : V → V → ℝ) (H : Fin (m + 1) → V)
    (h : Matrix.of P = stationaryRows π) : correction π P H = 0 := by
  have hQ : centered π P = 0 := by rw [centered, h, sub_self]
  apply PowerSeries.ext
  intro n
  simp [correction, hQ]

/-- Raise the pattern mass by its length in the generating variable, giving `z^m Pr(H)`.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (10)–(11). -/
noncomputable def hitNumerator {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) : PowerSeries ℝ := X ^ (m + 1) * C (markovProb π P H)

/-- The full overlap contributes one at degree zero, regardless of the transition weights.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (4). -/
theorem autocorrelation_constant {W : Type*} [DecidableEq W] {m : ℕ}
    (P : W → W → ℝ) (H : Fin (m + 1) → W) :
    constantCoeff ((markovAutocorrelation P H : Polynomial ℝ) : PowerSeries ℝ) = 1 := by
  change (markovAutocorrelation P H).coeff 0 = 1
  rw [markovAutocorrelation]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single (m + 1)]
  · simp only [Nat.sub_self, eq_self, ite_true]
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_right (by have := i.isLt; omega)]
  · intro j hj hne
    have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    rw [ite_eq_right (by omega)]
  · intro h
    exfalso
    apply h
    simp [autocorrSet]

/-- For the actual Markov functions the displayed denominator has constant coefficient one.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (4) and (11). -/
theorem markov_denominator_constant {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) :
    constantCoeff (denominator (markovAutocorrelation P H) (correction π P H)
      (hitNumerator π P H)) = 1 := by
  apply denominator_constant _ _ _ (autocorrelation_constant P H)
  simp [hitNumerator, zero_pow (Nat.succ_ne_zero m)]

private theorem match_full {W : Type*} {m : ℕ} (H w : Fin (m + 1) → W) :
    matchAt H w 0 ↔ w = H := by
  constructor
  · intro h
    funext i
    have he : (⟨0 + (i : ℕ), by simpa using i.isLt⟩ : Fin (m + 1)) = i :=
      Fin.ext (Nat.zero_add _)
    have hh := h.2 i (by simpa using i.isLt : 0 + (i : ℕ) < m + 1)
    rwa [he] at hh
  · intro h
    subst w
    refine ⟨by simp, fun j hj => ?_⟩
    exact congrArg H (Fin.ext (Nat.zero_add _))

private theorem occurrences_self {W : Type*} [DecidableEq W] {m : ℕ}
    (H : Fin (m + 1) → W) : occurrences H H = 1 := by
  have hmatch (j : Fin (m + 1)) (hj : 0 + j < m + 1) : H ⟨0 + j, hj⟩ = H j :=
    congrArg H (Fin.ext (Nat.zero_add _))
  unfold occurrences
  rw [show m + 1 + 1 - (m + 1) = 1 by omega, Finset.range_one]
  have he : ({0} : Finset ℕ).filter (fun i : ℕ => ∀ j : Fin (m + 1),
      ∀ hj : i + j < m + 1, H ⟨i + j, hj⟩ = H j) = {0} := by
    rw [Finset.filter_singleton, ite_eq_left (fun j hj => hmatch j hj)]
  rw [he, Finset.card_singleton]

/-- At the pattern length, the first end has exactly the mass of the pattern itself.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Definition 3(ii) and Eq. (10). -/
theorem coeff_firstEnd_at_length {m : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) : coeff (m + 1) (firstEndSeries π P H) = markovProb π P H := by
  classical
  rw [firstEndSeries, coeff_mk, Nat.sub_self, wordMass, Finset.sum_eq_single H]
  · simp [occurrences_self, match_full]
  · intro w _ hw
    simp [match_full, hw]
  · simp

/-- There cannot be a positive count below the pattern length, including for the empty text.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Definition 1. -/
theorem count_before_length {m n r : ℕ} (π : V → ℝ) (P : V → V → ℝ)
    (H : Fin (m + 1) → V) (hn : n < m + 1) (hr : 0 < r) :
    coeff n (countSeries π P H r) = 0 := by
  classical
  have hz (w : Fin n → V) : occurrences H w = 0 := by
    unfold occurrences
    rw [show n + 1 - (m + 1) = 0 by omega]
    rfl
  simp only [countSeries, wordMass, coeff_mk, hz, Ne.symm (Nat.ne_of_gt hr), ite_false,
    Finset.sum_const_zero]

end MathlibExt.Combinatorics.Words.MarkovPatternCounts
