/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.BlockCounting
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace WantedExt.Biology.StructuredCoalescentHMMWanted

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting

noncomputable section

/-- Boundary partitions of labelled haplotypes record the lineages of the local genealogy. -/
abbrev Genealogy (n K : ℕ) := Fin (K + 1) → Finpartition (univ : Finset (Fin n))

/-- Counts of derived, ancestral, and total lineages; an allelic count is used only below
the mutation, where every lineage lies wholly in one class. -/
def counts {n K : ℕ} (G : Genealogy n K) (D : Finset (Fin n))
    (i : Fin (K + 1)) : ℕ × ℕ × ℕ :=
  (((G i).parts.filter (· ⊆ D)).card,
    ((G i).parts.filter (fun a => Disjoint a D)).card, (G i).parts.card)

/-- The empty class stays empty. Nonempty classes require positive size and use Tavaré's
probability in units of twice the diploid class size. Impossible transitions have weight zero. -/
def lineageTransition (a b : ℕ) (duration size : ℝ) : ℝ :=
  if a = 0 then if b = 0 then 1 else 0
  else if b = 0 ∨ a < b ∨ size ≤ 0 then 0
  else tavareProb a b (duration / (2 * size))

/-- The observation factors of epoch `i` at derived-allele frequency `x`. With `a` and `b` the
`counts` (derived, ancestral and total lineages) at boundaries `i` and `i + 1`, and the duration
`t (i + 1) - t i`, the first entry (separate classes) is the product of `lineageTransition` for the
derived count at class size `N i * x` and for the ancestral count at class size `N i * (1 - x)`; the
second entry (merged population) is `lineageTransition` for the total count at size `N i`. -/
def observationFactors {n K : ℕ} (G : Genealogy n K) (D : Finset (Fin n))
    (t : Fin (K + 1) → ℝ) (N : Fin K → ℝ) (i : Fin K) (x : ℝ) : ℝ × ℝ :=
  let a := counts G D i.castSucc
  let b := counts G D i.succ
  let duration := t i.succ - t i.castSucc
  (lineageTransition a.1 b.1 duration (N i * x) *
      lineageTransition a.2.1 b.2.1 duration (N i * (1 - x)),
    lineageTransition a.2.2 b.2.2 duration (N i))

/-- The last positive-frequency epoch, with zero as a harmless default for an empty set. -/
def mutationEpoch {K d : ℕ} (frequency : Fin d → ℝ)
    (x : Fin (K + 1) → Fin d) : ℕ :=
  ((univ : Finset (Fin K)).filter (fun i => 0 < frequency (x i.castSucc))).sup Fin.val

/-- Fixed present and ancient endpoints, no recurrent origin, and a single derived clade
at the mutation boundary. The ancient endpoint is a zero-frequency sentinel beyond the epochs. -/
def Admissible {n K d : ℕ} [NeZero d] (G : Genealogy n K) (D : Finset (Fin n))
    (frequency : Fin d → ℝ) (present : Fin d) (x : Fin (K + 1) → Fin d) : Prop :=
  x 0 = present ∧ x (Fin.last K) = 0 ∧
    (∀ i : Fin K, x i.castSucc = 0 → x i.succ = 0) ∧
    ∃ m : Fin K, m.val = mutationEpoch frequency x ∧ D ∈ (G m.castSucc).parts

/-- Structured-coalescent likelihood of the boundary lineage counts given a trajectory `x`: zero
unless `x` is `Admissible`; otherwise the product, over the epochs `i` before
`mutationEpoch frequency x`, of the separate-class factor of `observationFactors` at frequency
`frequency (x i)`, times the product, over the epochs from it on, of the merged-population factor.
-/
def conditionalLikelihood {n K d : ℕ} [NeZero d] (G : Genealogy n K)
    (D : Finset (Fin n)) (t : Fin (K + 1) → ℝ) (N : Fin K → ℝ)
    (frequency : Fin d → ℝ) (present : Fin d) (x : Fin (K + 1) → Fin d) : ℝ := by
  classical
  exact if Admissible G D frequency present x then
    (∏ i ∈ (univ : Finset (Fin K)).filter (fun i => i.val < mutationEpoch frequency x),
      (observationFactors G D t N i (frequency (x i.castSucc))).1) *
    ∏ i ∈ (univ : Finset (Fin K)).filter (fun i => mutationEpoch frequency x ≤ i.val),
      (observationFactors G D t N i (frequency (x i.castSucc))).2
  else 0

/-- The observation factor of epoch `i` for a move from state `a` at boundary `i` to state `b` at
boundary `i + 1`, with the factors of `observationFactors` at frequency `frequency a`. A move to a
nonzero state from state `0`, or to a nonzero state in the last epoch, has factor `0`. A move to
state `0` has the merged-population factor when `a = 0` or the derived samples `D` form one block at
boundary `i`, and `0` otherwise. A move between nonzero states has the separate-class factor. -/
def emission {n K d : ℕ} [NeZero d] (G : Genealogy n K) (D : Finset (Fin n))
    (t : Fin (K + 1) → ℝ) (N : Fin K → ℝ) (frequency : Fin d → ℝ)
    (i : Fin K) (a b : Fin d) : ℝ :=
  if (a = 0 ∨ i.val + 1 = K) ∧ b ≠ 0 then 0
  else if b = 0 then
    if a = 0 ∨ D ∈ (G i.castSucc).parts then
      (observationFactors G D t N i (frequency a)).2 else 0
  else (observationFactors G D t N i (frequency a)).1

/-- The unnormalized prior weight of a trajectory `x`: the product over the epochs `i` of
`A s i (x i) (x (i + 1))` when `x 0 = present` and `x K = 0`, and `0` otherwise. The table `A` is
indexed by selection coefficient and epoch, and may be a discretized additive-selection
Wright–Fisher transition law in backward time; `likelihood` divides by `priorNormalizer`. -/
def priorWeight {K d : ℕ} [NeZero d] (A : ℝ → Fin K → Fin d → Fin d → ℝ)
    (s : ℝ) (present : Fin d) (x : Fin (K + 1) → Fin d) : ℝ :=
  if x 0 = present ∧ x (Fin.last K) = 0 then
    ∏ i : Fin K, A s i (x i.castSucc) (x i.succ) else 0

def priorNormalizer {K d : ℕ} [NeZero d] (A : ℝ → Fin K → Fin d → Fin d → ℝ)
    (s : ℝ) (present : Fin d) : ℝ := ∑ x, priorWeight A s present x

def likelihood {n K d : ℕ} [NeZero d] (G : Genealogy n K) (D : Finset (Fin n))
    (t : Fin (K + 1) → ℝ) (N : Fin K → ℝ) (frequency : Fin d → ℝ)
    (A : ℝ → Fin K → Fin d → Fin d → ℝ) (s : ℝ) (present : Fin d) : ℝ :=
  ∑ x, conditionalLikelihood G D t N frequency present x *
    (priorWeight A s present x / priorNormalizer A s present)

/-- One message-passing step with its arithmetic work. From a vector `v` with work count `c`, it
gives the vector whose entry `y` is `∑ x, v x * w x y` forward, or `∑ x, v x * w y x` backward, and
the work count `c + 2 d²`: each inner-loop update counts one real multiplication and one addition.
Input tables are read without recomputing previous messages; work on natural-number counters and
construction of the input tables are excluded. -/
def messageStep {d : ℕ} (w : Fin d → Fin d → ℝ) (backward : Bool)
    (v : Vector ℝ d × ℕ) : Vector ℝ d × ℕ :=
  let cells := Vector.ofFn fun y : Fin d =>
    (List.finRange d).foldl (fun (acc : ℝ × ℕ) x =>
      (acc.1 + v.1[x] * (if backward then w y x else w x y), acc.2 + 2)) (0, 0)
  (cells.map Prod.fst, v.2 + ∑ y : Fin d, cells[y].2)

/-- The forward or backward message tables, one message per boundary, with their work counts.
Forward: from the indicator of `present` at boundary `0`, with work `0`, entry `i + 1` is
`messageStep (w i) false` of entry `i`. Backward: from the indicator of state `0` at boundary `K`,
with work `0`, the message at boundary `i` is `messageStep (w i) true` of the one at boundary
`i + 1`; the list runs from boundary `0` to boundary `K`. -/
def messageTables {K d : ℕ} [NeZero d] (w : Fin K → Fin d → Fin d → ℝ)
    (present : Fin d) (backward : Bool) : List (Vector ℝ d × ℕ) :=
  if backward then
    ((List.finRange K).reverse.scanl (fun v i => messageStep (w i) true v)
      (Vector.ofFn (fun x => if x = 0 then 1 else 0), 0)).reverse
  else (List.finRange K).scanl (fun v i => messageStep (w i) false v)
    (Vector.ofFn (fun x => if x = present then 1 else 0), 0)

def message {d : ℕ} (tables : List (Vector ℝ d × ℕ)) (i : ℕ) (x : Fin d) : ℝ :=
  (tables.getD i (Vector.replicate d 0, 0)).1[x]

/-- Both message passes, the prior endpoint normalizer, the final likelihood sum and division,
and all posterior marginals.
Each posterior uses `d` products, `d` additions, and `d` divisions. -/
def inferenceWork {K d : ℕ} [NeZero d] (w v : Fin K → Fin d → Fin d → ℝ)
    (present : Fin d) : ℕ :=
  ((messageTables w present false).getD K (Vector.replicate d 0, 0)).2 +
    ((messageTables w present true).getD 0 (Vector.replicate d 0, 0)).2 +
    ((messageTables v present false).getD K (Vector.replicate d 0, 0)).2 +
    2 * d + 1 + 3 * (K + 1) * d

/-- Structured-coalescent hidden-Markov inference for the lineage counts of a labelled local
genealogy at a biallelic infinite-sites locus. Boundary partitions start with the sampled
haplotypes, coarsen toward the past, and end with one lineage. `D` labels the derived samples;
the unique mutation lies above their single lineage at `mutationEpoch`.

Epochs have strictly increasing generation times and positive diploid sizes. Class sizes are
`N i * frequency a`, `N i * (1 - frequency a)`, and `N i`; the observation factors reuse
`tavareProb` at duration divided by twice the class size. Empty allelic classes are absorbing.
The merged product starts at the last positive-frequency epoch, as in the source's indexing.

For any supplied finite, epoch-dependent, selection-dependent Markov transition table `A`,
including the discretized Wright–Fisher model with additive selection, the endpoint-conditioned
trajectory sum equals the tabulated forward likelihood. Backward and forward messages give
every posterior frequency marginal. Positive endpoint mass and positive evidence are explicit
conditions for these conditional probabilities. Distinct grid values identify states with
frequencies. Zero is absorbing in backward time, excluding recurrent mutations.

With the transition and observation tables precomputed, `inferenceWork` counts additions,
multiplications, and divisions in both passes, the prior normalizer, and all posteriors. Its bound
`12 * K * d^2` expresses `O(K d^2)`, while fixed endpoints leave `d^(K-1)` trajectories.
The likelihood is for the observed lineage counts, without additional labelled-topology factors.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, "An approximate full-likelihood method for
inferring selection and allele frequency trajectories from DNA sequence data", PLoS Genetics
15 (2019), e1008384, Materials and methods, equations (1)–(4), (9)–(10).
https://doi.org/10.1371/journal.pgen.1008384 -/
theorem_wanted structuredCoalescentHMM
    (n K d : ℕ) [NeZero d] (hK : 1 ≤ K) (hd : 2 ≤ d)
    (G : Genealogy n K) (D : Finset (Fin n))
    (hD : D.Nonempty ∧ D ≠ univ)
    (hG0 : (G 0).parts = (univ : Finset (Fin n)).image (fun a => {a}))
    (hGK : (G (Fin.last K)).parts = {univ})
    (hG : ∀ i : Fin K, ∀ a ∈ (G i.castSucc).parts,
      ∃ b ∈ (G i.succ).parts, a ⊆ b)
    (t : Fin (K + 1) → ℝ) (ht0 : t 0 = 0) (ht : StrictMono t)
    (N : Fin K → ℝ) (hN : ∀ i, 0 < N i)
    (frequency : Fin d → ℝ) (hfrequency : Function.Injective frequency)
    (hzero : frequency 0 = 0) (hgrid : ∀ a, a ≠ 0 → 0 < frequency a ∧ frequency a ≤ 1)
    (present : Fin d) (hpresent : present ≠ 0)
    (A : ℝ → Fin K → Fin d → Fin d → ℝ) (s : ℝ)
    (hA : ∀ i a b, 0 ≤ A s i a b) (hrows : ∀ i a, ∑ b, A s i a b = 1)
    (habsorb : ∀ i b, A s i 0 b = if b = 0 then 1 else 0)
    (hprior : 0 < priorNormalizer A s present)
    (hevidence : 0 < likelihood G D t N frequency A s present) :
    let L := conditionalLikelihood G D t N frequency present
    let p := fun x => priorWeight A s present x / priorNormalizer A s present
    let w := fun i a b => A s i a b * emission G D t N frequency i a b
    let v := fun (i : Fin K) a b =>
      if i.val + 1 = K ∧ b ≠ 0 then 0 else A s i a b
    let f := message (messageTables w present false)
    let b := message (messageTables w present true)
    let evidence := likelihood G D t N frequency A s present
    (∀ x, Admissible G D frequency present x →
      ∃ m : Fin K, m.val = mutationEpoch frequency x ∧
        (∀ i : Fin K, 0 < frequency (x i.castSucc) ↔ i.val ≤ m.val) ∧
        (counts G D m.castSucc).1 = 1 ∧
        (counts G D m.castSucc).2.2 =
          (counts G D m.castSucc).1 + (counts G D m.castSucc).2.1 ∧
        L x =
          (∏ i ∈ (univ : Finset (Fin K)).filter (fun i => i.val < m.val),
            (observationFactors G D t N i (frequency (x i.castSucc))).1) *
          ∏ i ∈ (univ : Finset (Fin K)).filter (fun i => m.val ≤ i.val),
            (observationFactors G D t N i (frequency (x i.castSucc))).2) ∧
    (∀ x, x 0 = present → x (Fin.last K) = 0 →
      L x = ∏ i : Fin K, emission G D t N frequency i (x i.castSucc) (x i.succ)) ∧
    (∀ x, 0 ≤ L x ∧ L x ≤ 1) ∧
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    priorNormalizer A s present = ∑ a, message (messageTables v present false) K a ∧
    evidence = ∑ x, L x * p x ∧
    (∀ a, f 0 a = if a = present then 1 else 0) ∧
    (∀ a, b K a = if a = 0 then 1 else 0) ∧
    (∀ i : Fin K, ∀ a, f i.succ.val a = ∑ a', f i.val a' * w i a' a) ∧
    (∀ i : Fin K, ∀ a, b i.val a = ∑ a', w i a a' * b i.succ.val a') ∧
    evidence = (∑ a, f K a) / priorNormalizer A s present ∧
    (∀ i : Fin (K + 1), ∑ a, b i.val a * f i.val a =
      priorNormalizer A s present * evidence) ∧
    (∀ i : Fin (K + 1), ∀ a,
      (∑ x, if x i = a then L x * p x else 0) / evidence =
        b i.val a * f i.val a / (∑ a', b i.val a' * f i.val a')) ∧
    inferenceWork w v present ≤ 12 * K * d ^ 2 ∧
    ((univ : Finset (Fin (K + 1) → Fin d)).filter
      (fun x => x 0 = present ∧ x (Fin.last K) = 0)).card = d ^ (K - 1)

end

end WantedExt.Biology.StructuredCoalescentHMMWanted
