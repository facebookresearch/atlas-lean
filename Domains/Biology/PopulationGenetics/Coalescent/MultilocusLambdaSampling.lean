/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite multilocus sampling and proposal weights for the Λ-coalescent

Haplotypes assign an allele to every locus of a finite panel, without recombination. A mixing law
on the frequency simplex gives the likelihood of a *specified ordering* of a sample, not the
probability of the count vector (which includes a multinomial coefficient). The conditional
sampling distribution (CSD) is a ratio of these ordered likelihoods.

The finite-level lookdown dynamics mutate one coordinate of one lineage, or replace the types
of a selected subset by its lowest-level type. `IsLookdownStationary` uses the forward rates of
this fixed-size process, not a backward recursion. The ancestry instead removes all but one
lineage of a merger. Its history weight uses the rates for events compatible with the observed
types and an ordered one-lineage likelihood at the root.

The trunk approximation has a frozen sample and a uniformly chosen trunk parent. Its law
mixes over the number of mutation steps before absorption; the corresponding stationary chain
resets to the trunk type distribution at each absorption event. The trunk reset rate here uses
Pitman's rates, which include the atom at zero in the binary term. In particular, the binary
Kingman reset rate is `n / 2`, not the rate `n` at which any pair containing a designated
lineage merges.

## Reference

* J. Koskela, P. A. Jenkins and D. Spanò, *Computational inference beyond Kingman's coalescent*,
  J. Appl. Probab. 52 (2015), 519–537, doi:10.1239/jap/1437658613, §§2–3.
-/

@[expose] public section

open Finset Matrix MeasureTheory unitInterval
open scoped BigOperators NNReal

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambda

open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent

/-- One allele at each locus of a finite multilocus panel. -/
abbrev Haplotype {L : Type*} (E : L → Type*) := (l : L) → E l

/-- A sample records the multiplicity of each multilocus haplotype. -/
abbrev Counts {L : Type*} (E : L → Type*) := Haplotype E → ℕ

variable {L : Type*} {E : L → Type*} [Fintype L] [DecidableEq L]
  [∀ l, Fintype (E l)] [∀ l, DecidableEq (E l)]

/-- The site-wise rates and row-stochastic mutation matrices of a multilocus model. -/
structure MutationModel (E : L → Type*) [∀ l, Fintype (E l)] [∀ l, DecidableEq (E l)] where
  rate : L → ℝ≥0
  transition : (l : L) → Matrix (E l) (E l) ℝ
  stochastic : ∀ l, transition l ∈ rowStochastic ℝ (E l)

/-- The total mutation-event rate for one haplotype. -/
def MutationModel.totalRate (M : MutationModel E) : ℝ := ∑ l, (M.rate l : ℝ)

/-- The mutation-event rate from `g` to `h`, including events that leave the type unchanged. -/
def MutationModel.eventRate (M : MutationModel E) : Matrix (Haplotype E) (Haplotype E) ℝ :=
  fun g h => ∑ l, ∑ a : E l,
    if Function.update g l a = h then (M.rate l : ℝ) * M.transition l (g l) a else 0

/-- The total number of lineages in the sample. -/
def sampleSize (n : Counts E) : ℕ := ∑ h, n h

/-- `k` copies of a single haplotype `h` (the unit count vector when `k = 1`). -/
def copies (h : Haplotype E) (k : ℕ) : Counts E := Pi.single h k

/-- Count the occurrences of each haplotype in a finite ordered sample. -/
def orderedCounts {b : ℕ} (x : Fin b → Haplotype E) : Counts E :=
  fun h => #{i | x i = h}

/-- Coordinate vectors of Mathlib's standard simplex, with the measurable structure inherited
from the finite product of real lines. -/
abbrev frequencyVectors (E : L → Type*) : Set (Haplotype E → ℝ) :=
  Set.range (fun x : Convexity.StdSimplex ℝ (Haplotype E) => fun h => x.weights h)

/-- The probability of a particular ordered sample with counts `n`, averaged over the law `μ`
of the frequency vector. There is no multinomial coefficient. -/
def orderedLikelihood (μ : ProbabilityMeasure (frequencyVectors E))
    (n : Counts E) : ℝ :=
  ∫ x, ∏ h, x.val h ^ n h ∂(μ : Measure (frequencyVectors E))

/-- The probability of a specified sequence of extra haplotypes of counts `m` given counts `n`.
When the conditioning likelihood is zero, the expression uses Lean's convention `x / 0 = 0`
and does not specify a conditional law. -/
def csd (μ : ProbabilityMeasure (frequencyVectors E)) (m n : Counts E) : ℝ :=
  orderedLikelihood μ (n + m) / orderedLikelihood μ n

/-- A finite lookdown reproduction event: members of `S` take the type of its lowest level. -/
def lookdownCopy {b : ℕ} (S : Finset (Fin b)) (x : Fin b → Haplotype E) : Fin b → Haplotype E :=
  fun i => if hi : i ∈ S then x (S.min' ⟨i, hi⟩) else x i

/-- The total mutation and merger event rate for `b` lineages, including self-events. -/
def totalEventRate (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E) (b : ℕ) : ℝ :=
  b * M.totalRate + totalMergerRate Λ b

/-- The fixed-size forward lookdown event rates, including diagonal self-events. -/
def lookdownRate (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    {b : ℕ} (x y : Fin b → Haplotype E) : ℝ :=
  (∑ i, ∑ l, ∑ a : E l,
    if Function.update x i (Function.update (x i) l a) = y then
      (M.rate l : ℝ) * M.transition l (x i l) a else 0) +
  ∑ S ∈ (univ : Finset (Fin b)).powerset,
    if lookdownCopy S x = y then mergerRate Λ b S.card else 0

/-- The ordered IID mixtures under `μ` are invariant for the finite-level forward lookdown
chains at every sample size. Equivalently their row vectors annihilate the finite-level
generators obtained by subtracting `totalEventRate` on the diagonal. -/
def IsLookdownStationary (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (μ : ProbabilityMeasure (frequencyVectors E)) : Prop :=
  ∀ (b : ℕ) (y : Fin b → Haplotype E),
    totalEventRate Λ M b * orderedLikelihood μ (orderedCounts y) =
      ∑ x : Fin b → Haplotype E, orderedLikelihood μ (orderedCounts x) * lookdownRate Λ M x y

/-- A backward event records the present haplotype and either a locus and previous allele,
or a merger size. Event labels distinguish multiple updates with the same predecessor. -/
abbrev Event {L : Type*} (E : L → Type*) :=
  (Haplotype E × (Σ l, E l)) ⊕ (Haplotype E × ℕ)

/-- The immediate predecessor sample under a labelled event. Only events with positive
compatible rates contribute to the ancestral history law. -/
def predecessor (n : Counts E) : Event E → Counts E
  | .inl (h, ⟨l, a⟩) => n - copies h 1 + copies (Function.update h l a) 1
  | .inr (h, k) => n - copies h (k - 1)

/-- The event rate with its observed type constraint: a mutation comes into the present
haplotype, and a merger can only join extant lineages of the same haplotype. -/
def compatibleRate (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E) (n : Counts E) :
    Event E → ℝ
  | .inl (h, ⟨l, a⟩) => n h * (M.rate l : ℝ) * M.transition l a (h l)
  | .inr (h, k) => (n h).choose k * mergerRate Λ (sampleSize n) k

/-- Unnormalised backward weights given a family of CSDs, exact or approximate. Invalid events
have weight zero. An unchanged allele is allowed as a mutation event with a self-transition. -/
def proposalWeight (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (π : Counts E → Counts E → ℝ) (n : Counts E) : Event E → ℝ
  | e@(.inl (h, ⟨l, a⟩)) =>
    compatibleRate Λ M n e *
      (π (copies (Function.update h l a) 1) (n - copies h 1) / π (copies h 1) (n - copies h 1))
  | e@(.inr (h, k)) => compatibleRate Λ M n e / π (copies h (k - 1)) (predecessor n e)

/-- The exact CSD formula divided by the total event rate. For a stationary lookdown law with
`Λ ≠ 0` and a current sample of size at least two and positive ordered likelihood, these
weights are normalized probabilities (see `optimalProposal_zeroVariance`). This total
function is zero at singleton roots and uses `x / 0 = 0` at zero denominators. -/
def exactProposal (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (μ : ProbabilityMeasure (frequencyVectors E)) (n : Counts E) (e : Event E) : ℝ :=
  if 1 < sampleSize n then proposalWeight Λ M (csd μ) n e / totalEventRate Λ M (sampleSize n)
  else 0

/-- The target mass of a labelled history from `n`: the product of the forward-compatible
step factors (rates divided by the total untyped event rate), times the root likelihood.
A history stops at its first singleton, and an incomplete or overshooting history has mass zero.
Time and choices among equally typed lineages have been integrated out. -/
def historyWeight (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (μ : ProbabilityMeasure (frequencyVectors E)) (n : Counts E) : List (Event E) → ℝ
  | [] => if sampleSize n = 1 then orderedLikelihood μ n else 0
  | e :: es => if 1 < sampleSize n then
      (compatibleRate Λ M n e / totalEventRate Λ M (sampleSize n)) *
        historyWeight Λ M μ (predecessor n e) es
    else 0

/-- The product of exact backward event weights on a complete history. This is a normalized
history law under the stationary lookdown, nonzero `Λ`, and positive observed likelihood
conditions of `exactProposal`; the empty history has weight one at a singleton root. -/
def historyProposal (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (μ : ProbabilityMeasure (frequencyVectors E)) (n : Counts E) : List (Event E) → ℝ
  | [] => if sampleSize n = 1 then 1 else 0
  | e :: es => exactProposal Λ M μ n e * historyProposal Λ M μ (predecessor n e) es

/-- The trunk reset rate, counting the atom at zero once through the binary merger term. -/
def trunkRate (Λ : Measure I) [IsFiniteMeasure Λ] (n : Counts E) : ℝ :=
  totalMergerRate Λ (sampleSize n + 1) / (sampleSize n + 1 : ℕ)

/-- The type distribution obtained by copying a uniformly chosen member of a nonempty trunk. -/
def trunkFrequencies (n : Counts E) (h : Haplotype E) : ℝ := n h / (sampleSize n : ℝ)

/-- A mutation-or-reset step of the trunk chain. Each row has the same reset contribution,
and the mutation part keeps the individual locus rates, including self-mutations. -/
def trunkTransition (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (n : Counts E) : Matrix (Haplotype E) (Haplotype E) ℝ :=
  fun g h => (M.eventRate g h + trunkRate Λ n * trunkFrequencies n h) /
    (M.totalRate + trunkRate Λ n)

/-- The geometric mixture for the extra lineage on a nonempty trunk with positive reset rate
`α`: for `j` mutations before absorption, the reset term carries `α / (θ + α)` and each mutation
step has matrix `M.eventRate / (θ + α)`. Read forward from the sampled trunk parent, this gives
the normalized absorption distribution under these conditions. This total formula also accepts
zero reset rates or empty trunks; its values there are not an absorption distribution. -/
def trunkCsd (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (n : Counts E) (h : Haplotype E) : ℝ :=
  ∑' j : ℕ, (trunkRate Λ n / (M.totalRate + trunkRate Λ n)) *
    (trunkFrequencies n ᵥ* (((M.totalRate + trunkRate Λ n)⁻¹ • M.eventRate) ^ j)) h

/-- The successive univariate CSDs of `k` additional identical haplotypes. The conditioning
sample grows by one copy at each step. This also defines a homogeneous approximation when
a family of approximate univariate CSDs is substituted. -/
def repeatedCsd (π : Counts E → Haplotype E → ℝ) (n : Counts E) (h : Haplotype E) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, π (n + copies h j) h

/-- The extension of a univariate CSD to homogeneous extra counts by successive conditioning.
Returns zero for mixed extra counts, which cannot occur in a single Λ-merger. The zero
extra count has probability one. -/
def homogeneousCsd (π : Counts E → Haplotype E → ℝ) (m n : Counts E) : ℝ :=
  if sampleSize m = 0 then 1 else
    ∑ h, if m = copies h (sampleSize m) then repeatedCsd π n h (sampleSize m) else 0

/-- The trunk CSD can use one measure `Λ₀` while the proposal uses a different target genealogy
`Λ`. In particular `Λ₀ = δ₀` uses the Stephens–Donnelly CSD without replacing the target
multiple-merger rates; see Koskela–Jenkins–Spanò, Definition 3.1. The total formula can return
zero mass for an event, and returns all zero weights when the normalizer is zero. Use as an
importance-sampling proposal requires a positive normalizer at nonterminal samples and
positive proposal mass on every history with positive target mass. -/
def trunkProposalWith (Λ Λ₀ : Measure I) [IsFiniteMeasure Λ] [IsFiniteMeasure Λ₀]
    (M : MutationModel E) (n : Counts E) (e : Event E) : ℝ :=
  let weight := proposalWeight Λ M (homogeneousCsd (trunkCsd Λ₀ M)) n
  if 1 < sampleSize n then
    weight e / ((∑ h, ∑ l, ∑ a : E l, weight (.inl (h, ⟨l, a⟩))) +
      ∑ h, ∑ k ∈ Icc 2 (n h), weight (.inr (h, k)))
  else 0

/-- The trunk-based backward proposal uses the target `Λ` also for the approximate CSD. It
multiplies univariate CSDs for homogeneous merger extras and normalizes over admissible events.
With zero total approximate weight this formula is zero; its use as a proposal requires a
positive normalizer and support for the target histories. -/
def trunkProposal (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E) (n : Counts E)
    (e : Event E) : ℝ := trunkProposalWith Λ Λ M n e

omit [∀ l, DecidableEq (E l)] in
/-- The reset rate is half the trunk size for unit pairwise merger rates (`Λ = δ₀`). -/
theorem trunkRate_dirac_zero (n : Counts E) :
    trunkRate (Measure.dirac 0) n = (sampleSize n : ℝ) / 2 := by
  rw [trunkRate, totalMergerRate_dirac_zero, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
  have hn : (sampleSize n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- At `Λ = δ₀` the trunk transition is the Stephens–Donnelly mutation-or-copy kernel:
a mutation has total rate `θ`, and copying a uniform sample member has rate `n / 2`. Equivalently,
in the convention that scales mutation by `2θ`, the copying probability is `n / (n + 2θ)`. -/
theorem trunkTransition_dirac_zero (M : MutationModel E) (n : Counts E) (g h : Haplotype E) :
    trunkTransition (Measure.dirac 0) M n g h =
      (M.eventRate g h + (sampleSize n : ℝ) / 2 * trunkFrequencies n h) /
        (M.totalRate + (sampleSize n : ℝ) / 2) := by
  rw [trunkTransition, trunkRate_dirac_zero]

/-- With no mutation events and a nonempty, positive-rate trunk, the extra lineage has the
empirical type distribution of the trunk. Only the zero-mutation term survives. -/
theorem trunkCsd_of_rate_zero (Λ : Measure I) [IsFiniteMeasure Λ] (M : MutationModel E)
    (hM : ∀ l, M.rate l = 0) (n : Counts E) (hα : trunkRate Λ n ≠ 0) (h : Haplotype E) :
    trunkCsd Λ M n h = trunkFrequencies n h := by
  have ht : M.totalRate = 0 := by simp [MutationModel.totalRate, hM]
  have hR : M.eventRate = 0 := by
    ext g k
    simp [MutationModel.eventRate, hM]
  rw [trunkCsd, ht, hR]
  rw [tsum_eq_single 0]
  · simp [hα]
  · intro j hj
    simp [zero_pow hj]

/-- The unit Kingman extra-lineage CSD is the geometric mutation-or-copy mixture with
copying rate `n / 2`. Its weight for `j` mutation steps is represented using the raw mutation
rate matrix and one factor `(θ + n / 2)⁻¹` per step. -/
theorem trunkCsd_dirac_zero (M : MutationModel E) (n : Counts E) (h : Haplotype E) :
    trunkCsd (Measure.dirac 0) M n h =
      ∑' j : ℕ, ((sampleSize n : ℝ) / 2 / (M.totalRate + (sampleSize n : ℝ) / 2)) *
        (trunkFrequencies n ᵥ*
          (((M.totalRate + (sampleSize n : ℝ) / 2)⁻¹ • M.eventRate) ^ j)) h := by
  rw [trunkCsd, trunkRate_dirac_zero]

end Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambda
