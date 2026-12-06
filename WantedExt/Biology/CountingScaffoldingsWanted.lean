/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.LahNumber
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Counting linear scaffoldings and prior adjacency probabilities -/

@[expose] public section

namespace WantedExt.Biology.CountingScaffoldingsWanted

/-- A labelled contig and one of its two distinct extremities. -/
abbrev Extremity (n : ℕ) := Fin n × Bool

abbrev Adjacency (n : ℕ) := Sym2 (Extremity n)
abbrev AdjacencySet (n : ℕ) := Finset (Adjacency n)

def otherEnd {n : ℕ} (v : Extremity n) : Extremity n := (v.1, !v.2)

/-- Each list entry specifies a contig's left extremity; its other end is on the right. -/
def chromosomeAdjacencies {n : ℕ} : List (Extremity n) → AdjacencySet n
  | x :: y :: xs => insert s(otherEnd x, y) (chromosomeAdjacencies (y :: xs))
  | _ => ∅

/-- Exactly `p` nonempty linear chromosomes, using every labelled contig once.
Only the resulting unordered adjacency set is retained, so chromosome order and reversal
are not counted separately. Zero chromosomes are excluded, including the empty genome. -/
noncomputable def scaffoldings (n p : ℕ) : Finset (AdjacencySet n) := by
  classical
  exact Finset.univ.filter fun A => 0 < p ∧
    ∃ chromosomes : List (List (Extremity n)),
      chromosomes.length = p ∧ (∀ c ∈ chromosomes, c ≠ []) ∧
      (chromosomes.flatten.map Prod.fst).Perm (Finset.univ : Finset (Fin n)).toList ∧
      chromosomes.foldl (fun edges c => edges ∪ chromosomeAdjacencies c) ∅ = A

noncomputable def scaffoldingCount (n p : ℕ) : ℕ := (scaffoldings n p).card

/-- Event probability under the uniform measure on scaffoldings. The measure is zero
when the scaffolding set is empty; positive-domain nonemptiness is part of the result. -/
noncomputable def scaffoldingProbability (n p : ℕ) (E : Set (AdjacencySet n)) : ℝ :=
  letI : MeasurableSpace (AdjacencySet n) := ⊤
  (MeasureTheory.Measure.uniformOfFinset (scaffoldings n p) E).toReal

/-- Already observed adjacencies remain certain; other adjacencies are scaffolding events. -/
noncomputable def extremityProbability {n : ℕ} (p : ℕ) (inData : Bool)
    (v₁ v₂ : Extremity n) : ℝ :=
  if inData then 1 else scaffoldingProbability n p {A | s(v₁, v₂) ∈ A}

/-- A gene at a contig end exposes both extremities exactly when its contig is a single gene. -/
def geneEnds {n : ℕ} (v : Extremity n) (singleGene : Bool) : Finset (Extremity n) :=
  if singleGene then {v, otherEnd v} else {v}

noncomputable def geneProbability {n : ℕ} (p : ℕ) (inData : Bool)
    (ends₁ ends₂ : Finset (Extremity n)) : ℝ :=
  if inData then 1 else
    scaffoldingProbability n p {A | ∃ v₁ ∈ ends₁, ∃ v₂ ∈ ends₂, s(v₁, v₂) ∈ A}

def rho (single₁ single₂ : Bool) : ℕ :=
  if single₁ then (if single₂ then 4 else 2) else (if single₂ then 2 else 1)

/-- The fragmentation factor; real division is totalized outside the positive domain. -/
noncomputable def fragmentation (n p : ℕ) : ℝ :=
  ((n : ℝ) - (p : ℝ)) / (2 * (n : ℝ) * ((n : ℝ) - 1))

/-- After joining `v₁` to `v₂`, their opposite ends become the ends of the merged contig. -/
def mergedOtherEnd {n : ℕ} (v₁ v₂ w : Extremity n) : Extremity n :=
  if w = otherEnd v₁ then otherEnd v₂ else
    if w = otherEnd v₂ then otherEnd v₁ else otherEnd w

/-- Relabel the remaining extremities as `n - 1` contigs, respecting the merged contig.
The equivalence removes exactly the specified joining edge and retains every other adjacency. -/
def MergingCorrespondence {n : ℕ} (p : ℕ) (v₁ v₂ : Extremity n) : Prop :=
  ∃ label : Extremity (n - 1) ≃ {w : Extremity n // w ≠ v₁ ∧ w ≠ v₂},
    (∀ w, (label (otherEnd w)).val = mergedOtherEnd v₁ v₂ (label w).val) ∧
    ∃ e : {A : AdjacencySet n // A ∈ scaffoldings n p ∧ s(v₁, v₂) ∈ A} ≃
        {B : AdjacencySet (n - 1) // B ∈ scaffoldings (n - 1) p},
      ∀ A, A.val = insert s(v₁, v₂)
        ((e A).val.image (Sym2.map (fun w => (label w).val)))

/-- **Counting scaffoldings and their prior adjacency probabilities.** For `n` labelled
linear contigs and `p` linear chromosomes, the independent adjacency-set count is
`n! / p! * 2^(n-p) * choose (n-1) (p-1)`.
There are no scaffoldings for `p = 0` or `p > n`. In the domain `1 ≤ p < n`, joining two fixed
extremities on different contigs corresponds to merging those contigs, and its uniform
probability is `f(n-1,p)/f(n,p) = (n-p)/(2*n*(n-1))`. Such extremities are not adjacent in the
data. At gene ends the probability is multiplied by `4`, `2`, or `1` when both, exactly one,
or neither contig is a single gene. For `n = p ≥ 1`, data adjacencies have probability one
and every new adjacency has probability zero.

For `P = fragmentation n p`, positive breakage cost `Br`, and logarithm base `b > 1`, the
leaf-cost condition `-log_b P < -log_b (1-P) + Br` holds if and only if
`b > ((1-P)/P)^(1/Br)`. The hypothesis `b > 1` makes explicit the source's convention that
costs lie between zero and infinity. The leaf-cost definitions and unchanged
dynamic-programming complexity describe the method using these priors.

Source: Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier and S. Bérard,
"Ancestral gene synteny reconstruction improves extant species scaffolding",
BMC Genomics 16 (Suppl 10) (2015), S11, Methods, Lemma 1, a priori adjacency probability
and the dynamic programming scheme,
https://doi.org/10.1186/1471-2164-16-S10-S11, PMCID PMC4603332. -/
public theorem_wanted scaffoldings_count_and_prior :
    (∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      scaffoldingCount n p = n.factorial / p.factorial * 2 ^ (n - p) *
        Nat.choose (n - 1) (p - 1)) ∧
    (∀ n p : ℕ, p = 0 ∨ n < p → scaffoldingCount n p = 0) ∧
    (∀ n p : ℕ, 1 ≤ p → p ≤ n → (scaffoldings n p).Nonempty ∧
      ∀ A ∈ scaffoldings n p, A.card = n - p) ∧
    (∀ n p : ℕ, 1 ≤ p → p < n → ∀ v₁ v₂ : Extremity n, v₁.1 ≠ v₂.1 →
      MergingCorrespondence p v₁ v₂ ∧
      extremityProbability p false v₁ v₂ =
        (scaffoldingCount (n - 1) p : ℝ) / (scaffoldingCount n p : ℝ) ∧
      extremityProbability p false v₁ v₂ = fragmentation n p) ∧
    (∀ n p : ℕ, 1 ≤ p → p < n → ∀ v₁ v₂ : Extremity n, v₁.1 ≠ v₂.1 →
      ∀ single₁ single₂ : Bool,
        geneProbability p false (geneEnds v₁ single₁) (geneEnds v₂ single₂) =
          (rho single₁ single₂ : ℝ) * fragmentation n p) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ inData : Bool, ∀ v₁ v₂ : Extremity n,
      extremityProbability n inData v₁ v₂ = if inData then 1 else 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ inData : Bool, ∀ ends₁ ends₂ : Finset (Extremity n),
      geneProbability n inData ends₁ ends₂ = if inData then 1 else 0) ∧
    (∀ n p : ℕ, 1 ≤ p → p < n → ∀ Br b : ℝ, 0 < Br → 1 < b →
      let P := fragmentation n p
      (-Real.logb b P < -Real.logb b (1 - P) + Br ↔
        b > ((1 - P) / P) ^ (1 / Br)))

end WantedExt.Biology.CountingScaffoldingsWanted
