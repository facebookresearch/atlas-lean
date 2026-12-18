/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.NashSearchProblems
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.MixedPayoffComputations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the search problems of Nash equilibria

* Matching pennies as a bimatrix game code `(2, 2, A, B)`, positively normalized, square and
  well formed: the uniform pair is an equilibrium, hence an answer of `bimatrixNash X`, of
  `polyApproxBimatrixNash c X` and of `unaryApproxBimatrixNash X`; the pure pair in which both
  players play `0` is not an equilibrium, and the column player gains `1` by switching, so it is
  rejected at every accuracy below `1`, for every length bound.
* The uniform pair coded with the codes `((2^20, 0), 2^21)` of `1/2`, not in lowest terms: its
  encoding is longer than the input, so it is no answer of `polyApproxBimatrixNash c X` or of
  `unaryApproxBimatrixNash X`, while it is an answer of `polyApproxBimatrixNash c (X^2)`.
* A code with no rows is malformed: its only answer is the empty bitstring.
* A three-player game code in which each player is paid `1` for matching the next player: the
  position of a profile and the payoffs it reads, and two pure profiles, one an exact
  equilibrium, hence an answer of `approxNash 3 X` at accuracy `2`, and one where player `1`
  gains `1` by switching, which is rejected at accuracy `2`.
-/

namespace CSLibExtTest.GameTheory.NashSearchProblems

open Convexity MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NashEquilibriumGuaranteedPayoff
  (RatCode ratValue IsMatrix)
open MathlibExt.GameTheory MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.GameTheory.MixedNashExistence
open Cslib.Complexity Cslib.GameTheory.NashSearch

private abbrev one : RatCode := ((1, 0), 1)

private abbrev zero : RatCode := ((0, 0), 1)

private abbrev half : RatCode := ((1, 0), 2)

/-- A code of `1/2` that is not in lowest terms. -/
private abbrev longHalf : RatCode := ((2 ^ 20, 0), 2 ^ 21)

/-! ### Matching pennies -/

/-- Matching pennies: player 1 is paid `1` when the coins match, player 2 when they differ. -/
private abbrev pennies : BimatrixCode :=
  (2, 2, [[one, zero], [zero, one]], [[zero, one], [one, zero]])

private theorem pennies_wellFormed : pennies.WellFormed := by
  unfold BimatrixCode.WellFormed IsMatrix
  decide

private theorem pennies_normalized : pennies.PositivelyNormalized := by
  have h : ∀ M ∈ [pennies.2.2.1, pennies.2.2.2], ∀ row ∈ M, ∀ q ∈ row, q = one ∨ q = zero := by
    decide
  intro M hM row hrow q hq
  rcases h M hM row hrow q hq with rfl | rfl <;> norm_num [ratValue]

private theorem pennies_rowPayoff (i j : Fin 2) :
    pennies.rowPayoff i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [BimatrixCode.rowPayoff, entryValue, ratValue]

private theorem pennies_colPayoff (i j : Fin 2) :
    pennies.colPayoff i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [BimatrixCode.colPayoff, entryValue, ratValue]

/-- The uniform mixed strategy on two pure strategies. -/
private noncomputable def uniform : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

private theorem uniform_code : IsStrategyCode [half, half] uniform := by
  refine ⟨rfl, by decide, fun i => ?_⟩
  fin_cases i <;> simp [uniform, ratValue]

private theorem uniform_longCode : IsStrategyCode [longHalf, longHalf] uniform := by
  refine ⟨rfl, by decide, fun i => ?_⟩
  fin_cases i <;> norm_num [uniform, ratValue]

/-- The codes `[1, 0]` code the point mass at the pure strategy `0`. -/
example : IsStrategyCode [one, zero] (StdSimplex.single (0 : Fin 2)) := by
  refine ⟨rfl, by decide, fun i => ?_⟩
  fin_cases i <;> simp [ratValue]

/-- The codes `[1/2, 1/2]` do not code the point mass at `0`. -/
example : ¬ IsStrategyCode [half, half] (StdSimplex.single (0 : Fin 2)) := by
  rintro ⟨-, -, h⟩
  have := h 0
  norm_num [ratValue] at this

private theorem uniform_nash :
    IsBimatrixNash pennies.rowPayoff pennies.colPayoff uniform uniform := by
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp [bilinPayoff, uniform, pennies_rowPayoff, Finsupp.single_apply]
  · fin_cases j <;> simp [bilinPayoff, uniform, pennies_colPayoff, Finsupp.single_apply] <;>
      norm_num

/-- The column player gains `1` by switching from the pure pair `(0, 0)` to column `1`. -/
private theorem zero_gain (x y : StdSimplex ℝ (Fin 2)) (hx : IsStrategyCode [one, zero] x)
    (hy : IsStrategyCode [one, zero] y) :
    bilinPayoff pennies.colPayoff x (StdSimplex.single 1) =
      bilinPayoff pennies.colPayoff x y + 1 := by
  have hx0 := hx.2.2 0
  have hx1 := hx.2.2 1
  have hy0 := hy.2.2 0
  have hy1 := hy.2.2 1
  simp only [ratValue] at hx0 hx1 hy0 hy1
  simp [bilinPayoff, pennies_colPayoff, Fin.sum_univ_two, Finsupp.single_apply, hx0, hx1, hy0,
    hy1]

private theorem pennies_answer {Sol : List Bool → BimatrixCode → List RatCode × List RatCode → Prop}
    (y : List Bool) :
    decodedSearch BimatrixCode.WellFormed Sol (bitEncode pennies) y = true ↔
      ∃ c, y = bitEncode c ∧ Sol (bitEncode pennies) pennies c :=
  decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode pennies) pennies_wellFormed y

/-- The uniform pair is an answer of BIMATRIX with answers of length at most the input length. -/
example : bimatrixNash Polynomial.X (bitEncode pennies) (bitEncode ([half, half], [half, half])) =
    true :=
  (pennies_answer _).2 ⟨_, rfl, by simp only [Polynomial.eval_X]; decide +kernel,
    uniform, uniform, uniform_code, uniform_code, uniform_nash⟩

/-- The pure pair `(0, 0)` is no answer of BIMATRIX, for any length bound. -/
example (p : Polynomial ℕ) :
    bimatrixNash p (bitEncode pennies) (bitEncode ([one, zero], [one, zero])) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨c, hc, -, x, y, hx, hy, hxy⟩ := (pennies_answer _).1 h
  obtain rfl := toEncoding.encode_injective hc
  have := hxy.2 (StdSimplex.single 1)
  rw [zero_gain x y hx hy] at this
  linarith

/-- A code with no rows is malformed, so its only answer is the empty bitstring. -/
example (p : Polynomial ℕ) :
    bimatrixNash p (bitEncode ((0, 2, [], []) : BimatrixCode)) [] = true :=
  (decodedSearch_eq_true_iff_of_not_valid (fun I hI => by
    rw [bitDecode_bitEncode, Option.some.injEq] at hI
    exact hI ▸ fun h => absurd h.1 (lt_irrefl 0)) _).2 rfl

private theorem pennies_approx_answer
    {Sol : List Bool → BimatrixCode → List RatCode × List RatCode → Prop} (y : List Bool) :
    decodedSearch (fun G : BimatrixCode => G.WellFormed ∧ G.PositivelyNormalized ∧ G.1 = G.2.1)
        Sol (bitEncode pennies) y = true ↔
      ∃ c, y = bitEncode c ∧ Sol (bitEncode pennies) pennies c :=
  decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode pennies)
    ⟨pennies_wellFormed, pennies_normalized, rfl⟩ y

/-- The uniform pair, an exact equilibrium, is an additive `ε`-approximate one for every
`ε ≥ 0`. -/
private theorem uniform_approx {ε : ℝ} (hε : 0 ≤ ε) :
    IsAdditiveApproxBimatrixNash ε pennies.rowPayoff pennies.colPayoff uniform uniform := by
  have h := (isAdditiveApproxBimatrixNash_zero_iff_isBimatrixNash _ _ _ _).2 uniform_nash
  refine ⟨hε, fun i => (h.2.1 i).trans ?_, fun j => (h.2.2 j).trans ?_⟩ <;> linarith

/-- The uniform pair, an exact equilibrium, is an answer of the `n^{-c}` approximation with
answers of length at most the input length. -/
example (c : ℝ) :
    polyApproxBimatrixNash c Polynomial.X (bitEncode pennies)
      (bitEncode ([half, half], [half, half])) = true :=
  (pennies_approx_answer _).2 ⟨_, rfl, by simp only [Polynomial.eval_X]; decide +kernel,
    uniform, uniform, uniform_code, uniform_code, uniform_approx (by positivity)⟩

/-- The uniform pair in the long codes of `1/2` is an answer of the `n^{-c}` approximation with
answers of length at most the square of the input length. -/
example (c : ℝ) :
    polyApproxBimatrixNash c (Polynomial.X ^ 2) (bitEncode pennies)
      (bitEncode ([longHalf, longHalf], [longHalf, longHalf])) = true :=
  (pennies_approx_answer _).2 ⟨_, rfl,
    (by simp only [Polynomial.eval_pow, Polynomial.eval_X]; decide +kernel), uniform, uniform,
    uniform_longCode, uniform_longCode, uniform_approx (by positivity)⟩

/-- The uniform pair in the long codes of `1/2` is no answer of the `n^{-c}` approximation with
answers of length at most the input length: its encoding is longer than the input. -/
example (c : ℝ) :
    polyApproxBimatrixNash c Polynomial.X (bitEncode pennies)
      (bitEncode ([longHalf, longHalf], [longHalf, longHalf])) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨w, hw, hlen, -⟩ := (pennies_approx_answer _).1 h
  obtain rfl := toEncoding.encode_injective hw
  rw [Polynomial.eval_X] at hlen
  revert hlen
  decide +kernel

/-- For `c > 0`, the pure pair `(0, 0)` is no answer of the `n^{-c}` approximation, for any
length bound: the column player gains `1 > 2^{-c}`. -/
example {c : ℝ} (hc : 0 < c) (p : Polynomial ℕ) :
    polyApproxBimatrixNash c p (bitEncode pennies) (bitEncode ([one, zero], [one, zero])) =
      false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨w, hw, -, x, y, hx, hy, hxy⟩ := (pennies_approx_answer _).1 h
  obtain rfl := toEncoding.encode_injective hw
  have h1 := hxy.2.2 1
  rw [zero_gain x y hx hy] at h1
  have h2 : ((2 : ℕ) : ℝ) ^ (-c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simp only [Nat.cast_ofNat] at h2 h1
  linarith

private theorem pennies_unary_answer
    {Sol : List Bool → BimatrixCode × List Bool → List RatCode × List RatCode → Prop}
    (u y : List Bool) :
    decodedSearch (fun I : BimatrixCode × List Bool =>
        I.1.WellFormed ∧ I.1.PositivelyNormalized ∧ I.1.1 = I.1.2.1)
        Sol (bitEncode (pennies, u)) y = true ↔
      ∃ c, y = bitEncode c ∧ Sol (bitEncode (pennies, u)) (pennies, u) c :=
  decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode (pennies, u))
    ⟨pennies_wellFormed, pennies_normalized, rfl⟩ y

/-- With `u` of length `3`, the accuracy is `1/4`: the uniform pair is an answer with answers of
length at most the input length. -/
example : unaryApproxBimatrixNash Polynomial.X (bitEncode (pennies, [true, true, true]))
    (bitEncode ([half, half], [half, half])) = true :=
  (pennies_unary_answer _ _).2 ⟨_, rfl, by simp only [Polynomial.eval_X]; decide +kernel,
    uniform, uniform, uniform_code, uniform_code, uniform_approx (by positivity)⟩

/-- With `u` of length `3`, the pure pair `(0, 0)` is no answer, for any length bound. -/
example (p : Polynomial ℕ) : unaryApproxBimatrixNash p (bitEncode (pennies, [true, true, true]))
    (bitEncode ([one, zero], [one, zero])) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨w, hw, -, x, y, hx, hy, hxy⟩ := (pennies_unary_answer _ _).1 h
  obtain rfl := toEncoding.encode_injective hw
  have h1 := hxy.2.2 1
  rw [zero_gain x y hx hy] at h1
  norm_num at h1

/-- With `u` of length `3`, the uniform pair in the long codes of `1/2` is no answer with answers
of length at most the input length: its encoding is longer than the input. -/
example : unaryApproxBimatrixNash Polynomial.X (bitEncode (pennies, [true, true, true]))
    (bitEncode ([longHalf, longHalf], [longHalf, longHalf])) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨w, hw, hlen, -⟩ := (pennies_unary_answer _ _).1 h
  obtain rfl := toEncoding.encode_injective hw
  rw [Polynomial.eval_X] at hlen
  revert hlen
  decide +kernel

/-! ### A three-player game -/

/-- The three-player game in which player `i` is paid `1` when it plays as player `i + 1`
(mod `3`) does, with payoffs listed in the order `000, 001, 010, 011, 100, 101, 110, 111`. -/
private abbrev matching : GameCode :=
  ([2, 2, 2], [[one, one, zero, zero, zero, zero, one, one],
    [one, zero, zero, one, one, zero, zero, one],
    [one, zero, one, zero, zero, one, zero, one]])

private theorem matching_wellFormed : matching.WellFormed 3 := by
  unfold GameCode.WellFormed
  decide

private theorem matching_strategies (i : Fin 3) : matching.1.getD i 0 = 2 := by
  fin_cases i <;> rfl

/-- The pure profile `s` of the game code. -/
private def pure (s : Fin 3 → Fin 2) : ∀ i : Fin 3, matching.Strategy i :=
  fun i => Fin.cast (matching_strategies i).symm (s i)

/-- The profile `(1, 0, 1)` has position `5`. -/
example : matching.profileIndex (pure ![1, 0, 1]) = 5 := by decide

/-- Every payoff of the game is at most `1`. -/
private theorem matching_payoff_le_one (i : Fin 3) (t : ∀ j : Fin 3, matching.Strategy j) :
    matching.payoff i t ≤ 1 := by
  unfold GameCode.payoff
  generalize matching.profileIndex t = k
  fin_cases i <;> rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [ratValue]

/-- The code of the point mass at `b` among two pure strategies. -/
private def massCode (b : Fin 2) : List RatCode := if b = 0 then [one, zero] else [zero, one]

private theorem massCode_isStrategyCode (b : Fin 2) :
    IsStrategyCode (massCode b) (StdSimplex.single b) := by
  refine ⟨?_, ?_, fun a => ?_⟩
  · fin_cases b <;> rfl
  · fin_cases b <;> decide
  · fin_cases b <;> fin_cases a <;> simp [massCode, ratValue]

private theorem pure_isProfileCode (s : Fin 3 → Fin 2) :
    IsProfileCode matching [massCode (s 0), massCode (s 1), massCode (s 2)]
      fun i => StdSimplex.single (pure s i) := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · exact massCode_isStrategyCode (s 0)
  · exact massCode_isStrategyCode (s 1)
  · exact massCode_isStrategyCode (s 2)

/-- A code determines the mixed strategy it codes. -/
private theorem eq_of_isStrategyCode {k : ℕ} {c : List RatCode} {x x' : StdSimplex ℝ (Fin k)}
    (hx : IsStrategyCode c x) (hx' : IsStrategyCode c x') : x = x' :=
  StdSimplex.ext (Finsupp.ext fun a => (hx.2.2 a).trans (hx'.2.2 a).symm)

/-- The expected costs, the negated payoffs, at a pure profile and at a pure deviation from it. -/
private theorem pure_costs (s : Fin 3 → Fin 2) (i : Fin 3) (a : matching.Strategy i) :
    expectedPayoff (fun j b => -matching.payoff j b) (fun j => StdSimplex.single (pure s j)) i =
        -matching.payoff i (pure s) ∧
      pureExpectedPayoff (fun j b => -matching.payoff j b)
          (fun j => StdSimplex.single (pure s j)) i a =
        -matching.payoff i (Function.update (pure s) i a) := by
  refine ⟨expectedPayoff_single _ _ _, ?_⟩
  unfold pureExpectedPayoff
  have h : Function.update (fun j => StdSimplex.single (R := ℝ) (pure s j)) i
      (StdSimplex.single a) = fun j => StdSimplex.single (Function.update (pure s) i a j) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [h, expectedPayoff_single]

private theorem matching_answer
    {Sol : List Bool → GameCode × ℕ → List (List RatCode) → Prop} (y : List Bool) :
    decodedSearch (fun I : GameCode × ℕ => I.1.WellFormed 3 ∧ 1 ≤ I.2) Sol
        (bitEncode (matching, 2)) y = true ↔
      ∃ c, y = bitEncode c ∧ Sol (bitEncode (matching, 2)) (matching, 2) c :=
  decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode (matching, 2))
    ⟨matching_wellFormed, by norm_num⟩ y

/-- Everyone playing `0` is an exact equilibrium, so it is an answer at accuracy `2`. -/
example : approxNash 3 Polynomial.X (bitEncode (matching, 2))
    (bitEncode [massCode 0, massCode 0, massCode 0]) = true := by
  refine (matching_answer _).2 ⟨_, rfl, by simp only [Polynomial.eval_X]; decide +kernel,
    _, pure_isProfileCode ![0, 0, 0], by norm_num, fun i a => ?_⟩
  obtain ⟨h1, h2⟩ := pure_costs ![0, 0, 0] i a
  have h0 : matching.payoff i (pure ![0, 0, 0]) = 1 := by
    have : matching.profileIndex (pure ![0, 0, 0]) = 0 := by decide
    unfold GameCode.payoff
    rw [this]
    fin_cases i <;> simp [ratValue]
  have := matching_payoff_le_one i (Function.update (pure ![0, 0, 0]) i a)
  rw [h1, h2, h0]
  norm_num
  linarith

/-- In the profile `(0, 0, 1)`, player `1` is paid `0` and gains `1` by switching to `1`, so the
profile is no answer at accuracy `2`. -/
example : approxNash 3 Polynomial.X (bitEncode (matching, 2))
    (bitEncode [massCode 0, massCode 0, massCode 1]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨c, hc, -, σ, hσ, -, hdev⟩ := (matching_answer _).1 h
  obtain rfl := toEncoding.encode_injective hc
  have hσ' : σ = fun i => StdSimplex.single (pure ![0, 0, 1] i) := by
    funext i
    exact eq_of_isStrategyCode (hσ.2 i) ((pure_isProfileCode ![0, 0, 1]).2 i)
  subst hσ'
  have hdev1 := hdev 1 (pure ![0, 1, 1] 1)
  obtain ⟨h1, h2⟩ := pure_costs ![0, 0, 1] 1 (pure ![0, 1, 1] 1)
  have hi : matching.profileIndex (pure ![0, 0, 1]) = 1 := by decide
  have hj : matching.profileIndex (Function.update (pure ![0, 0, 1]) 1 (pure ![0, 1, 1] 1)) = 3 :=
    by decide
  rw [h1, h2] at hdev1
  simp only [GameCode.payoff, hi, hj] at hdev1
  norm_num [ratValue] at hdev1

end CSLibExtTest.GameTheory.NashSearchProblems
