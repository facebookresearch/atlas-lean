/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path

/-!
# Forward histories of the Λ-coalescent in the infinitely-many-sites model

We use the **ordered-type, unlabelled-mutation** convention of Birkner, Blath and
Steinrücken (2011), §2.1 and Appendix A.1. The finite ordered list of (mutation path,
positive multiplicity) pairs is represented by canonical renumbering of mutations in order
of first occurrence. Paths run from the outermost mutation toward the ancestor, which is
implicit and never labelled. The list type itself permits invalid lists; the forward histories
start at `root` and generate only genetrees by the moves below.

The initial event branches to one ancestral type of size `k ≥ 2`, with probability
`g(n,k) q(k,1)`. Afterward mutation competes with the block-counting clock of rate `q_b`,
and the block count, when it changes, grows by a jump of the reversed block-counting process.
At the target size the next block-counting event stops the history instead. The one-lineage
sample is the root and has no mutation events. Histories record the root and the sampled
configuration but not the cemetery state. The weights define the laws on a countable space;
see the companion `WantedExt` module for the sampling and reversal statements.

## Reference

M. Birkner, J. Blath and M. Steinrücken, *Importance sampling for Lambda-coalescents in the
infinitely many sites model*, Theor. Popul. Biol. 79 (2011), 155–173,
[arXiv:1105.1836](https://arxiv.org/abs/1105.1836), §2.1–2.2 and Appendix A.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open scoped ENNReal NNReal

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites

open LambdaCoalescent

/-- Ordered mutation paths with their sample multiplicities. Valid configurations have distinct
paths ending at the implicit root, no repeated mutation within a path, positive multiplicities,
and identical suffixes after any common mutation. Reachable configurations have their mutation
labels in first-occurrence order (`canonicalize`). -/
abbrev Genetree := List (List ℕ × ℕ)

/-- The total multiplicity of the types. -/
def sampleSize (x : Genetree) : ℕ := (x.map Prod.snd).sum

/-- The root: a single lineage with an empty mutation path. -/
def root : Genetree := [([], 1)]

/-- Leave the type order unchanged and replace mutation labels by their zero-based indices in
order of first appearance. In particular this does not distinguish paths which differ only by
renaming mutations. -/
def canonicalize (x : Genetree) : Genetree :=
  let labels := (x.flatMap Prod.fst).eraseDups
  x.map fun (path, count) => (path.map fun a => labels.idxOf a, count)

/-- Grow type `i` by `l` copies in the forward direction, with zero-based type indices.
An out-of-bounds type index leaves the list unchanged. -/
def expandType (x : Genetree) (i l : ℕ) : Genetree :=
  x.modify i fun (path, count) => (path, count + l)

/-- Mutate one lineage of type `i`. A singleton type is replaced in place; otherwise its count
is decreased by one and the new singleton is inserted in gap `j`. The result is canonically
renumbered. Both indices are zero-based; valid gaps for a list of length `d` are `0` through `d`.
An out-of-bounds type index, zero multiplicity, or out-of-bounds insertion gap (for a
repeated type) leaves the input unchanged. -/
def mutateType (x : Genetree) (i j : ℕ) : Genetree :=
  match x[i]? with
  | none | some (_, 0) => x
  | some (path, count + 1) =>
    let fresh := (x.flatMap Prod.fst).foldl max 0 + 1
    let mutated := (fresh :: path, 1)
    if count = 0 then canonicalize (x.set i mutated)
    else if j ≤ x.length then canonicalize ((x.set i (path, count)).insertIdx j mutated)
    else x

noncomputable section

variable (Λ : Measure I) [IsFiniteMeasure Λ]

/-- The off-diagonal block-counting rate `q(b,j)` as a nonnegative extended real, zero outside
`1 ≤ j < b`. The corresponding Λ-coalescent rate for a particular merger is `mergerRate`. -/
def blockJumpRate (b j : ℕ) : ℝ≥0∞ :=
  if 1 ≤ j ∧ j < b then
    ENNReal.ofReal ((b.choose (b + 1 - j) : ℝ) * mergerRate Λ b (b + 1 - j))
  else 0

/-- `g(n,m)` of Appendix A.1, equation (A.2): the expected time spent at `m`, using the existing
Λ block-counting generator and continuous-time path law started at `n`. It is set to zero
outside `2 ≤ m ≤ n`; in particular it does not count the time at the absorbing state `1`. -/
def blockGreen (n m : ℕ) : ℝ≥0∞ :=
  if hm : 2 ≤ m ∧ m ≤ n then
    let Q := blockCountingGenerator Λ n
    let start : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let target : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm.2⟩
    ∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ),
      if ctmcPath Q start ω t.toNNReal = target then (1 : ℝ≥0∞) else 0)
      ∂(ctmcInputMeasure (isRateMatrix_blockCountingGenerator Λ n))
  else 0

/-- The total rate of the next competing event at `b ≥ 2`: `br + q_b`. -/
def eventRate (r : ℝ≥0) (b : ℕ) : ℝ≥0∞ :=
  b * (r : ℝ≥0∞) + ENNReal.ofReal (totalMergerRate Λ b)

open scoped Classical in
/-- The forward state-to-state probability in §2.1, equation (2.1), and Algorithm A.1.
The separate initial branch from `root` is followed by a mutation at rate `r` per lineage or
an expansion given by the reversed block-counting rate and a frequency-weighted type choice.
All insertion gaps which produce the same canonical successor contribute to its probability.
The missing row mass at size `n` goes to the cemetery (`stopMass`). At a skipped block
count the state is unreachable, and we give it zero forward weight. -/
def forwardStep (r : ℝ≥0) (n : ℕ) (x y : Genetree) : ℝ≥0∞ :=
  let b := sampleSize x
  let c := sampleSize y
  if x = root then
    if 2 ≤ c ∧ c ≤ n ∧ y = [([], c)] then blockGreen Λ n c * blockJumpRate Λ c 1 else 0
  else if 2 ≤ b ∧ b ≤ n ∧ blockGreen Λ n b ≠ 0 then
    if c = b then
      ∑ i ∈ range x.length,
        let count := (x[i]?.getD ([], 0)).2
        if count = 1 then
          if y = mutateType x i 0 then (r : ℝ≥0∞) / eventRate Λ r b else 0
        else
          ∑ j ∈ range (x.length + 1),
            if y = mutateType x i j then
              ((r : ℝ≥0∞) * count / (x.length + 1 : ℕ)) / eventRate Λ r b
            else 0
    else if b < c ∧ c ≤ n then
      ∑ i ∈ range x.length,
        if y = expandType x i (c - b) then
          blockGreen Λ n c / blockGreen Λ n b * blockJumpRate Λ c b / eventRate Λ r b *
            ((x[i]?.getD ([], 0)).2 : ℝ≥0∞) / b
        else 0
    else 0
  else 0

open scoped Classical in
/-- Probability that the next event stops the history. For size `n ≥ 2` it is the probability
that the block-counting clock wins over the mutation clock; the size-one sample stops at the root.
An empty or wrong-size sample cannot stop. -/
def stopMass (r : ℝ≥0) (n : ℕ) (x : Genetree) : ℝ≥0∞ :=
  if n = 1 ∧ x = root then 1
  else if 2 ≤ n ∧ sampleSize x = n then ENNReal.ofReal (totalMergerRate Λ n) / eventRate Λ r n
  else 0

/-- The product of edge weights over consecutive pairs of a finite history, with empty product
`1`. The weight of a rooted, stopped history also accounts for its start and stop. -/
def pathProduct (step : Genetree → Genetree → ℝ≥0∞) : List Genetree → ℝ≥0∞
  | x :: y :: rest => step x y * pathProduct step (y :: rest)
  | _ => 1

open scoped Classical in
/-- Forward mass of a finite history in chronological order, including its final stop event
but not the cemetery as a list entry. A history not starting at `root` has zero mass. -/
def forwardHistoryMass (r : ℝ≥0) (n : ℕ) (h : List Genetree) : ℝ≥0∞ :=
  if h.head? = some root then
    match h.getLast? with
    | some x => pathProduct (forwardStep Λ r n) h * stopMass Λ r n x
    | none => 0
  else 0

open scoped Classical in
/-- `G⁽ⁿ⁾(x)`, the sum of forward masses of stopped size-`n` histories visiting `x`. It counts
an entire stopped history once, not once for every visit. -/
def visitMass (r : ℝ≥0) (n : ℕ) (x : Genetree) : ℝ≥0∞ :=
  ∑' h : List Genetree, if x ∈ h then forwardHistoryMass Λ r n h else 0

open scoped Classical in
/-- Target mass on histories listed in **reverse** order. It is the forward history mass
restricted to histories whose sample is `x`, not a normalized law. -/
def targetHistoryMass (r : ℝ≥0) (x : Genetree) (h : List Genetree) : ℝ≥0∞ :=
  if h.head? = some x then forwardHistoryMass Λ r (sampleSize x) h.reverse else 0

/-- `p(x)`, the sampling probability: sum the masses of the histories ending in `x`, at its own
sample size. -/
def samplingMass (r : ℝ≥0) (x : Genetree) : ℝ≥0∞ :=
  ∑' h : List Genetree, targetHistoryMass Λ r x h

/-- The optimal proposal on histories listed in reverse order, obtained by conditioning on `x`.
It is a probability law when `0 < p(x) < ⊤`. -/
def optimalHistoryMass (r : ℝ≥0) (x : Genetree) (h : List Genetree) : ℝ≥0∞ :=
  targetHistoryMass Λ r x h / samplingMass Λ r x

open scoped Classical in
/-- Candidate reversed transition from `x` to its predecessor `y`, with the root absorbing.
Away from the root and on the positive finite visit-mass support it is `G(y)/G(x) * P(y,x)`.
No conditional probability is asserted at an unreachable configuration. -/
def backwardStep (r : ℝ≥0) (n : ℕ) (x y : Genetree) : ℝ≥0∞ :=
  if x = root then (if y = root then 1 else 0)
  else if visitMass Λ r n x = 0 then 0
  else visitMass Λ r n y / visitMass Λ r n x * forwardStep Λ r n y x

/-- For a proposal of total mass one that is positive on every positive-mass target history,
the mean of the likelihood-ratio weight is the sampling mass. See Birkner–Blath–Steinrücken
(2011), §2.2, equations (2.4)–(2.7). -/
theorem targetHistoryMass_div_mul_tsum (r : ℝ≥0) (x : Genetree)
    (Q : List Genetree → ℝ≥0∞) (hQ : ∑' h, Q h = 1)
    (hsupp : ∀ h, 0 < targetHistoryMass Λ r x h → 0 < Q h) :
    (∑' h, targetHistoryMass Λ r x h / Q h * Q h) = samplingMass Λ r x := by
  unfold samplingMass
  refine tsum_congr fun h => ?_
  apply ENNReal.div_mul_cancel'
  · intro hzero
    by_contra hpos
    exact (ne_of_gt (hsupp h (pos_iff_ne_zero.mpr hpos))) hzero
  · intro hinf
    have hle : Q h ≤ 1 := hQ ▸ le_tsum Q h
    simp [hinf] at hle

/-- Conditioning on a positive, finite sampling mass gives a normalized optimal proposal. -/
theorem optimalHistoryMass_tsum_eq_one (r : ℝ≥0) (x : Genetree)
    (hp : samplingMass Λ r x ≠ 0) (hfin : samplingMass Λ r x ≠ ⊤) :
    (∑' h, optimalHistoryMass Λ r x h) = 1 := by
  simp only [optimalHistoryMass, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel hp hfin

/-- The exact conditional proposal has a constant likelihood-ratio weight equal to the sampling
mass. See Birkner–Blath–Steinrücken (2011), §2.2, equation (2.8). -/
theorem targetHistoryMass_div_optimalHistoryMass (r : ℝ≥0) (x : Genetree) (h : List Genetree)
    (hp : samplingMass Λ r x ≠ 0) (hfin : samplingMass Λ r x ≠ ⊤)
    (hh : 0 < optimalHistoryMass Λ r x h) :
    targetHistoryMass Λ r x h / optimalHistoryMass Λ r x h = samplingMass Λ r x := by
  have hle := le_tsum (targetHistoryMass Λ r x) h
  have ha : targetHistoryMass Λ r x h ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin))
  have hq : optimalHistoryMass Λ r x h ≠ ⊤ := ENNReal.div_ne_top ha hp
  rw [← ENNReal.mul_div_cancel_right (ne_of_gt hh) hq (a := samplingMass Λ r x)]
  congr 1
  exact (ENNReal.mul_div_cancel hp hfin).symm

end

end MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites
