/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SATSharpness.lean`, lines 13–56, and
`lean/ComparatorChallenges/SATVariance.lean`, lines 11–52
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
The source files and the applicable license files name no copyright holder or authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: the uniform and product laws, prefix and iterated survival,
and the first-failure statistics. This version uses ATLAS's existing proper clauses
and clause satisfaction, and does not reuse the comparator proofs.
-/

module

public import CSLibExt.Combinatorics.RandomKSat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

/-!
# Random k-SAT streams

A stream is indexed by the natural numbers and consists of proper clauses drawn
independently from the same uniform law. The survival event requires a single
assignment that satisfies all clauses in the prefix. Separately, the finite
clause average defines a step operator on functions of assignment sets. Iterating
it from the nonemptiness indicator gives survival values and a totalized lifetime.

## References

- OpenAI, [SATSharpness.lean, lines 13–56](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATSharpness.lean#L13-L56), for the stream and survival definitions.
- OpenAI, [SATVariance.lean, lines 11–52](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATVariance.lean#L11-L52), for the first-failure and cutoff definitions.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENat ENNReal

namespace Cslib.Combinatorics.RandomKSat

variable {n k : ℕ}

/-- **Measurable proper clauses.** Use the discrete measurable space on proper clauses. -/
scoped instance properClauseMeasurableSpace (n k : ℕ) :
    MeasurableSpace (ProperClause n k) := ⊤

/-- **Discrete proper-clause space.** Every subset of the proper-clause space is measurable. -/
scoped instance properClauseDiscreteMeasurableSpace (n k : ℕ) :
    DiscreteMeasurableSpace (ProperClause n k) := ⟨fun _ => by trivial⟩

/-- **Uniform proper-clause law.** The uniform measure on all proper clauses, totalized
on the empty clause space. -/
def clauseLaw (n k : ℕ) : Measure (ProperClause n k) :=
  ProbabilityTheory.uniformOn Set.univ

/-- **Normalization of the clause law.** If a proper clause exists, the uniform clause
law has total mass one. -/
instance clauseLaw_isProbabilityMeasure (n k : ℕ) [Nonempty (ProperClause n k)] :
    IsProbabilityMeasure (clauseLaw n k) := by
  unfold clauseLaw
  infer_instance

/-- **Independent clause stream law.** The infinite product of the uniform clause law
when the proper-clause space is nonempty. -/
def streamLaw (n k : ℕ) [Nonempty (ProperClause n k)] :
    Measure (ℕ → ProperClause n k) :=
  Measure.infinitePi (fun _ : ℕ => clauseLaw n k)

/-- **Normalization of the stream law.** The independent clause stream has total mass one. -/
instance streamLaw_isProbabilityMeasure (n k : ℕ) [Nonempty (ProperClause n k)] :
    IsProbabilityMeasure (streamLaw n k) := by
  unfold streamLaw
  infer_instance

/-- **Survival of a clause prefix.** One assignment in `S` must satisfy every clause
with index below `g`. -/
def PrefixSurvives (S : Finset (Fin n → Bool)) (ω : ℕ → ProperClause n k) (g : ℕ) : Prop :=
  ∃ a ∈ S, ∀ j < g, ClauseSat a (ω j)

/-- **Common assignment for prefix survival.** Survival is equivalent to the existence of
one witness shared by all clauses in the prefix. -/
theorem prefixSurvives_iff (S : Finset (Fin n → Bool)) (ω : ℕ → ProperClause n k) (g : ℕ) :
    PrefixSurvives S ω g ↔ ∃ a ∈ S, ∀ j < g, ClauseSat a (ω j) := by
  rfl

/-- **Block-kill probability.** The real mass under the stream law of the complement
of prefix survival. The clause space must be nonempty. -/
def blockKillProbability [Nonempty (ProperClause n k)]
    (S : Finset (Fin n → Bool)) (g : ℕ) : ℝ :=
  (streamLaw n k ({ω | PrefixSurvives S ω g}ᶜ)).toReal

/-- **Block-kill probability at zero.** Before any clauses are read, the kill probability
is zero for a nonempty assignment set and one for an empty set. -/
theorem blockKillProbability_zero [Nonempty (ProperClause n k)]
    (S : Finset (Fin n → Bool)) :
    blockKillProbability (k := k) S 0 = if S.Nonempty then 0 else 1 := by
  have h (ω : ℕ → ProperClause n k) : PrefixSurvives S ω 0 ↔ S.Nonempty := by
    rw [prefixSurvives_iff]
    simp [Finset.nonempty_def]
  by_cases hs : S.Nonempty <;> simp [blockKillProbability, h, hs]

/-- **Proper-clause averaging step.** Average `f` over the sets left by filtering `S`
with one proper clause. The empty mean is zero by totalized division. -/
def clauseStep (k : ℕ) (f : Finset (Fin n → Bool) → ℝ)
    (S : Finset (Fin n → Bool)) : ℝ :=
  (∑ c : ProperClause n k, f (S.filter fun a => ClauseSat a c)) /
    (Fintype.card (ProperClause n k) : ℝ)

/-- **Iterated survival value.** Iterate the proper-clause averaging step from the real
indicator of nonemptiness of the assignment set. -/
def survivalValue (k : ℕ) : ℕ → Finset (Fin n → Bool) → ℝ
  | 0 => fun S => if S.Nonempty then 1 else 0
  | m + 1 => clauseStep k (survivalValue k m)

/-- **Survival value at zero.** At time zero the value is one if `S` is nonempty
and zero otherwise. -/
theorem survivalValue_zero (k : ℕ) (S : Finset (Fin n → Bool)) :
    survivalValue k 0 S = (if S.Nonempty then 1 else 0) := by
  rfl

/-- **Survival when all clauses kill.** The one-step survival value is zero if no
proper clause leaves a witness in `S`. -/
theorem survivalValue_one_eq_zero_of (S : Finset (Fin n → Bool))
    (h : ∀ (c : ProperClause n k) (a : Fin n → Bool), a ∈ S → ¬ ClauseSat a c) :
    survivalValue k 1 S = 0 := by
  have hz (c : ProperClause n k) :
      survivalValue k 0 (S.filter fun a => ClauseSat a c) = 0 := by
    have hempty : ¬ (S.filter fun a => ClauseSat a c).Nonempty := by
      rintro ⟨a, ha⟩
      have mem := Finset.mem_filter.mp ha
      exact h c a mem.1 mem.2
    simp [survivalValue_zero, hempty]
  change clauseStep k (survivalValue k 0) S = 0
  simp only [clauseStep, hz, Finset.sum_const_zero, zero_div]

/-- **Totalized survival lifetime.** Sum the survival values over all natural times,
including time zero, using the totalized real infinite sum. -/
def lifetime (k : ℕ) (S : Finset (Fin n → Bool)) : ℝ :=
  ∑' m : ℕ, survivalValue k m S

/-- **First failing prefix.** The infimum in `ℕ∞` of lengths at which no assignment
survives, with value `⊤` when none fails. -/
def firstFailure (ω : ℕ → ProperClause n k) : ℕ∞ :=
  ⨅ (g : ℕ) (_ : ¬ PrefixSurvives Finset.univ ω g), (g : ℕ∞)

/-- **Lower bounds on first failure.** A number is a lower bound on first failure
exactly when it is a lower bound on every failing prefix length. -/
theorem le_firstFailure_iff (ω : ℕ → ProperClause n k) (t : ℕ∞) :
    t ≤ firstFailure ω ↔
      ∀ g : ℕ, ¬ PrefixSurvives Finset.univ ω g → t ≤ (g : ℕ∞) := by
  simp only [firstFailure, le_iInf_iff]

/-- **Unbounded first-failure statistic.** The natural projection of first failure
cast into the reals; a never-failing stream projects to zero. -/
def unboundedFirstFailure (ω : ℕ → ProperClause n k) : ℝ :=
  ((firstFailure ω).toNat : ℝ)

/-- **Unbounded statistic at infinity.** The natural projection of a never-failing
stream gives zero. -/
theorem unboundedFirstFailure_of_top {ω : ℕ → ProperClause n k} (h : firstFailure ω = ⊤) :
    unboundedFirstFailure ω = 0 := by
  simp only [unboundedFirstFailure, h, ENat.toNat_top, Nat.cast_zero]

/-- **Clipped first-failure statistic.** Clip in `ℕ∞` at the natural floor of `B * n`,
then project to `ℕ` and cast to `ℝ`. A negative cutoff gives a natural cutoff of zero. -/
def clippedFirstFailure (B : ℝ) (ω : ℕ → ProperClause n k) : ℝ :=
  ((min (firstFailure ω) (⌊B * (n : ℝ)⌋₊ : ℕ∞)).toNat : ℝ)

/-- **First failure at or after the cutoff.** If the first failing prefix is at or
beyond the cutoff, the clipped value is the natural cutoff cast to `ℝ`. -/
theorem clippedFirstFailure_of_cap_le (B : ℝ) {ω : ℕ → ProperClause n k}
    (h : (⌊B * (n : ℝ)⌋₊ : ℕ∞) ≤ firstFailure ω) :
    clippedFirstFailure B ω = (⌊B * (n : ℝ)⌋₊ : ℝ) := by
  simp only [clippedFirstFailure, min_eq_right h, ENat.toNat_natCast]

/-- **Unbounded statistic at finite failure.** If first failure is the natural
length `m`, its unbounded statistic is `m` cast into the reals. -/
theorem unboundedFirstFailure_of_nat {ω : ℕ → ProperClause n k} {m : ℕ}
    (h : firstFailure ω = (m : ℕ∞)) : unboundedFirstFailure ω = (m : ℝ) := by
  simp only [unboundedFirstFailure, h, ENat.toNat_natCast]

/-- **First failure at or before the cutoff.** If first failure is no later than the
natural cutoff, clipping does not change the first-failure statistic. -/
theorem clippedFirstFailure_of_failure_le (B : ℝ) {ω : ℕ → ProperClause n k}
    (h : firstFailure ω ≤ (⌊B * (n : ℝ)⌋₊ : ℕ∞)) :
    clippedFirstFailure B ω = unboundedFirstFailure ω := by
  simp only [clippedFirstFailure, unboundedFirstFailure, min_eq_left h]

/-- **Clipped first-failure variance.** The real projection of the extended
nonnegative variance of the clipped statistic under the independent stream law. -/
def clippedFirstFailureVariance (n k : ℕ) [Nonempty (ProperClause n k)] (B : ℝ) : ℝ :=
  (ProbabilityTheory.evariance
    (clippedFirstFailure (n := n) (k := k) B) (streamLaw n k)).toReal

/-! ### Rewriting laws for downstream probability calculations -/

/-- **Uniform clause mass.** The mass of an event is its counting measure divided by
    the number of proper clauses. -/
theorem clauseLaw_apply (A : Set (ProperClause n k)) :
    clauseLaw n k A = Measure.count A / (Nat.card (ProperClause n k) : ℝ≥0∞) := by
  rw [clauseLaw, ProbabilityTheory.uniformOn_univ, Nat.card_eq_fintype_card]

/-- **Product representation of the stream law.** All natural-indexed marginals
    are the same uniform proper-clause law. -/
theorem streamLaw_eq_infinitePi (n k : ℕ) [Nonempty (ProperClause n k)] :
    streamLaw n k = Measure.infinitePi (fun _ : ℕ => clauseLaw n k) := by
  rfl

/-- **Block-kill mass formula.** Compute the block-kill probability as the real
    projection of the mass of the failing streams. -/
theorem blockKillProbability_eq_mass [Nonempty (ProperClause n k)]
    (S : Finset (Fin n → Bool)) (g : ℕ) :
    blockKillProbability (k := k) S g = (streamLaw n k {ω | ¬ PrefixSurvives S ω g}).toReal := by
  rfl

/-- **Finite mean for a clause step.** Sum the value of the survivor set over each
    proper clause and divide by the number of clauses. -/
theorem clauseStep_eq_sum (k : ℕ) (f : Finset (Fin n → Bool) → ℝ)
    (S : Finset (Fin n → Bool)) :
    clauseStep k f S = (∑ c : ProperClause n k, f (S.filter fun a => ClauseSat a c)) /
      (Fintype.card (ProperClause n k) : ℝ) := by
  rfl

/-- **One more survival step.** At time `m + 1`, apply the clause averaging
    operator to the survival function at time `m`. -/
theorem survivalValue_succ (k m : ℕ) (S : Finset (Fin n → Bool)) :
    survivalValue k (m + 1) S = clauseStep k (survivalValue k m) S := by
  rfl

/-- **Survival sum formula for lifetime.** Lifetime is the sum of the survival
    values including time zero, with the usual totalized real sum convention. -/
theorem lifetime_eq_tsum (k : ℕ) (S : Finset (Fin n → Bool)) :
    lifetime k S = ∑' m : ℕ, survivalValue k m S := by
  rfl

/-- **Extended variance formula.** Take the extended variance of the clipped
    statistic under the stream law and project the result to the reals. -/
theorem clippedFirstFailureVariance_eq (n k : ℕ) [Nonempty (ProperClause n k)] (B : ℝ) :
    clippedFirstFailureVariance n k B = (ProbabilityTheory.evariance
      (clippedFirstFailure (n := n) (k := k) B) (streamLaw n k)).toReal := by
  rfl

end Cslib.Combinatorics.RandomKSat
