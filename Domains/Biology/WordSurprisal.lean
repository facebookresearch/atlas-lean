/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Data.List.Infix

/-!
# Surprisal of a word in its context

For a distribution `P` on finite sentences (lists over a vocabulary `V`, with an implicit final
end symbol), the prefix probability of `u` is the total mass of the sentences beginning with `u`;
the next-symbol mass after `u` is `P u` for termination (`none`) and the prefix probability of
`u ++ [w]` for a word `w` (`some w`); the next-symbol probability divides that mass by the prefix
mass; and the word surprisal in base `b` is the bit surprisal of that probability divided by
`log₂ b`.

The main result `wordSurprisal_spec` says, for a countable vocabulary `V`, a base `b > 1`
and a prefix of positive probability: the empty prefix has probability one; the next-symbol
probability is at most one and its base-`b` logarithm is nonpositive away from zero; the word
surprisal is `-log_b P(w | u)` (infinity at probability zero); and at base two it is
`InformationTheory.surprisal`, in bits.

## References

* John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001), Sections 1
  and 4, https://doi.org/10.3115/1073336.1073357.
* Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2, Equation (2),
  https://doi.org/10.1016/j.cognition.2007.05.006.
* John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1,
  https://doi.org/10.1111/lnc3.12196.
-/

@[expose] public section

namespace WantedExt.Biology.WordSurprisalWanted

open scoped ENNReal

/-- The prefix probability of a word string `u` under a distribution `P` on finite sentences: the
total probability of the sentences that begin with `u`, `u` itself included. A list represents a
sentence with its final end symbol implicit. -/
noncomputable def prefixProbability {V : Type*} (P : PMF (List V)) (u : List V) : ℝ≥0∞ :=
  P.toOuterMeasure {y | u <+: y}

/-- The mass of each possible next symbol after the prefix `u`: for the end symbol (`none`), the
probability `P u` of the completed sentence `u`; for a word `w` (`some w`), the prefix probability
of `u` followed by `w`. -/
noncomputable def nextSymbolMass {V : Type*} (P : PMF (List V)) (u : List V) :
    Option V → ℝ≥0∞
  | none => P u
  | some w => prefixProbability P (u ++ [w])

noncomputable def nextSymbolProbability {V : Type*} (P : PMF (List V)) (u : List V)
    (w : Option V) : ℝ≥0∞ :=
  nextSymbolMass P u w / prefixProbability P u

/-- The surprisal in base `b` of the next symbol `w` after the prefix `u`: the surprisal in bits of
the next-symbol probability `P(w | u)`, the mass of `w` after `u` divided by the prefix probability
of `u`, divided by `log₂ b`. Intended for `1 < b`. -/
noncomputable def wordSurprisal {V : Type*} (P : PMF (List V)) (b : ℝ) (u : List V)
    (w : Option V) : ℝ≥0∞ :=
  InformationTheory.surprisal (nextSymbolProbability P u w) /
    ENNReal.ofReal (Real.logb 2 b)

/-- For a probability distribution on finite sentences over a countable vocabulary, the empty
prefix has probability one. After a positive-probability prefix, the next-symbol probability is
its extension mass divided by the prefix mass, with termination using the completed sentence's
mass. Surprisal in any real base `b > 1` is the extended nonnegative value `-log_b P(w | u)`,
with infinity at probability zero. At base two it is `InformationTheory.surprisal`, in bits.
Sentences are lists with an implicit final end symbol, including the empty list; next symbols
are `Option V`, whose `none` constructor is distinct from every vocabulary symbol `some w`.

Sources: John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001),
Sections 1 and 4, https://doi.org/10.3115/1073336.1073357;
Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2, Equation (2),
https://doi.org/10.1016/j.cognition.2007.05.006;
John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1,
https://doi.org/10.1111/lnc3.12196. -/
public theorem wordSurprisal_spec {V : Type*} [Countable V] (P : PMF (List V))
    (b : ℝ) (hb : 1 < b) (u : List V) (hu : 0 < prefixProbability P u) (w : Option V) :
    prefixProbability P [] = 1 ∧
    nextSymbolProbability P u w ≤ 1 ∧
    (nextSymbolProbability P u w ≠ 0 →
      0 ≤ -Real.logb b (nextSymbolProbability P u w).toReal) ∧
    wordSurprisal P b u w =
      (if nextSymbolProbability P u w = 0 then ∞
       else ENNReal.ofReal (-Real.logb b (nextSymbolProbability P u w).toReal)) ∧
    wordSurprisal P 2 u w = InformationTheory.surprisal (nextSymbolProbability P u w)
    := by
  have huniv : P.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff P Set.univ).mpr (Set.subset_univ _)
  have hle1 : prefixProbability P u ≤ 1 := by
    have h : P.toOuterMeasure {y | u <+: y} ≤ P.toOuterMeasure Set.univ :=
      P.toOuterMeasure.mono (Set.subset_univ _)
    rw [huniv] at h
    exact h
  have htop : prefixProbability P u ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
  have hmass : nextSymbolMass P u w ≤ prefixProbability P u := by
    cases w with
    | none =>
      simp only [nextSymbolMass, prefixProbability]
      have hsub : ({u} : Set (List V)) ⊆ {y | u <+: y} := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact List.prefix_rfl
      have h : P.toOuterMeasure {u} ≤ P.toOuterMeasure {y | u <+: y} :=
        P.toOuterMeasure.mono hsub
      rw [PMF.toOuterMeasure_apply_singleton] at h
      exact h
    | some w =>
      simp only [nextSymbolMass, prefixProbability]
      apply P.toOuterMeasure.mono
      intro y hy
      exact (List.prefix_append u [w]).trans hy
  have hle : nextSymbolProbability P u w ≤ 1 := by
    simp only [nextSymbolProbability]
    rw [ENNReal.div_le_iff hu.ne' htop, one_mul]
    exact hmass
  refine ⟨?_, hle, ?_, ?_, ?_⟩
  · exact (PMF.toOuterMeasure_apply_eq_one_iff P _).mpr fun y _ => List.nil_prefix
  · intro hq0
    have hqtop : nextSymbolProbability P u w ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    have hr1 : (nextSymbolProbability P u w).toReal ≤ 1 := by
      have h := (ENNReal.toReal_le_toReal hqtop ENNReal.one_ne_top).mpr hle
      rwa [ENNReal.toReal_one] at h
    exact neg_nonneg.mpr (Real.logb_nonpos hb ENNReal.toReal_nonneg hr1)
  · have hlogb : 0 < Real.logb 2 b := Real.logb_pos one_lt_two hb
    by_cases hq0 : nextSymbolProbability P u w = 0
    · rw [ite_eq_left hq0]
      unfold wordSurprisal
      rw [hq0, InformationTheory.surprisal_zero,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    · rw [ite_eq_right hq0]
      unfold wordSurprisal
      rw [InformationTheory.surprisal_of_ne_zero hq0, ← ENNReal.ofReal_div_of_pos hlogb]
      congr 1
      have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hb' : Real.log b ≠ 0 := (Real.log_pos hb).ne'
      simp only [Real.logb]
      field_simp
  · unfold wordSurprisal
    rw [Real.logb_self_eq_one one_lt_two, ENNReal.ofReal_one, div_one]

end WantedExt.Biology.WordSurprisalWanted
