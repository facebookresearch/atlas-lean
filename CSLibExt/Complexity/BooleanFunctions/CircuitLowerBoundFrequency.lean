/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.Computability.Complexity

/-!
# Infinitely-often and almost-everywhere circuit lower bounds

For a class of nonuniform circuit families and a pointwise size bound, the two
notions differ in how often each admissible family must fail to match a language.
The family is quantified first in both notions. An individual failure length has
at least one input on which the circuit gives the wrong answer. The circuit
signature and size measure are parameters: for example, using `Circuit.size`
counts gates, and the class can impose restrictions on depth and available gates.

## References

* Lijie Chen, Xin Lyu, and R. Ryan Williams, *Almost-Everywhere Circuit Lower Bounds
  from Non-Trivial Derandomization*, FOCS 2020, pp. 1–12, §I, “The Infinitely-Often
  Separation Drawback” and “The Infinitely-Often Barrier in Complexity Theory.”
-/

public section

namespace Cslib.Complexity.BooleanFunctions

open Cslib.Circuits Filter MetaMathlibExt.ComplexityTheory

variable {σ : Signature}

/-- **Almost-everywhere circuit lower bound.** For each family `C` in the given class `𝒞`
of one-output Boolean circuits with interpretation `I`, if the size `size (C n)` is at most
`s n` at every length, then, for all sufficiently large `n` (with the threshold allowed to
depend on `C`), `C n` fails to compute the length-`n` slice of `L`. The bitstring input is
`List.ofFn x` in index order. This is nonmembership in the infinitely-often class at the given
bound; see Chen, Lyu, and Williams, FOCS 2020, §I. If there is no size-bounded family in `𝒞`,
the statement is vacuous. -/
def AlmostEverywhereCircuitHard (I : Interpretation σ Bool)
    (𝒞 : Set ((n : ℕ) → Circuit σ n 1)) (size : {n : ℕ} → Circuit σ n 1 → ℕ)
    (s : ℕ → ℕ) (L : DecisionProblem) : Prop :=
  ∀ C ∈ 𝒞, (∀ n, size (C n) ≤ s n) →
    ∀ᶠ n in atTop, ¬ (C n).Computes I (single fun x => L (List.ofFn x))

/-- **Infinitely-often circuit lower bound.** For each family `C` in the given class `𝒞`
of one-output Boolean circuits with interpretation `I` and size at most `s n` at every length,
there are arbitrarily large lengths `n` at which `C n` fails to compute `L` on `n`-bit inputs
(`List.ofFn x`, in index order). This is the weaker notion discussed in Chen, Lyu, and Williams,
FOCS 2020, §I, “The Infinitely-Often Separation Drawback.” If there is no size-bounded family
in `𝒞`, the statement is vacuous. -/
def InfinitelyOftenCircuitHard (I : Interpretation σ Bool)
    (𝒞 : Set ((n : ℕ) → Circuit σ n 1)) (size : {n : ℕ} → Circuit σ n 1 → ℕ)
    (s : ℕ → ℕ) (L : DecisionProblem) : Prop :=
  ∀ C ∈ 𝒞, (∀ n, size (C n) ≤ s n) →
    ∃ᶠ n in atTop, ¬ (C n).Computes I (single fun x => L (List.ofFn x))

private theorem not_computes_iff {I : Interpretation σ Bool} {L : DecisionProblem}
    {n : ℕ} {c : Circuit σ n 1} :
    (¬ c.Computes I (single fun x => L (List.ofFn x))) ↔
      ∃ x : Fin n → Bool, c.eval I x 0 ≠ L (List.ofFn x) := by
  classical
  simp only [Circuit.Computes, not_forall, funext_iff, single_apply]
  exact exists_congr fun _ => ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩

/-- **Tail characterization.** Each admissible, size-bounded family has a threshold beyond
which its circuit has a counterexample input at every length. -/
theorem almostEverywhereCircuitHard_iff {I : Interpretation σ Bool}
    {𝒞 : Set ((n : ℕ) → Circuit σ n 1)} {size : {n : ℕ} → Circuit σ n 1 → ℕ}
    {s : ℕ → ℕ} {L : DecisionProblem} :
    AlmostEverywhereCircuitHard I 𝒞 size s L ↔
      ∀ C ∈ 𝒞, (∀ n, size (C n) ≤ s n) →
        ∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin n → Bool, (C n).eval I x 0 ≠ L (List.ofFn x) := by
  simp only [AlmostEverywhereCircuitHard, eventually_atTop, not_computes_iff]

/-- **Unbounded-length characterization.** For every admissible, size-bounded family and
starting length, some length at or beyond the start has a counterexample input. -/
theorem infinitelyOftenCircuitHard_iff {I : Interpretation σ Bool}
    {𝒞 : Set ((n : ℕ) → Circuit σ n 1)} {size : {n : ℕ} → Circuit σ n 1 → ℕ}
    {s : ℕ → ℕ} {L : DecisionProblem} :
    InfinitelyOftenCircuitHard I 𝒞 size s L ↔
      ∀ C ∈ 𝒞, (∀ n, size (C n) ≤ s n) →
        ∀ N : ℕ, ∃ n ≥ N, ∃ x : Fin n → Bool, (C n).eval I x 0 ≠ L (List.ofFn x) := by
  simp only [InfinitelyOftenCircuitHard, frequently_atTop, not_computes_iff]

/-- **Almost-everywhere implies infinitely-often.** If every admissible size-bounded family
fails at every sufficiently large length, each fails at arbitrarily large lengths. -/
theorem AlmostEverywhereCircuitHard.infinitelyOften {I : Interpretation σ Bool}
    {𝒞 : Set ((n : ℕ) → Circuit σ n 1)} {size : {n : ℕ} → Circuit σ n 1 → ℕ}
    {s : ℕ → ℕ} {L : DecisionProblem} (h : AlmostEverywhereCircuitHard I 𝒞 size s L) :
    InfinitelyOftenCircuitHard I 𝒞 size s L :=
  fun C hC hsize => (h C hC hsize).frequently

end Cslib.Complexity.BooleanFunctions
