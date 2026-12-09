/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.JukesCantor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Ring

/-! # Monotypic alignments make every Jukes–Cantor topology optimal -/

@[expose] public section

namespace WantedExt.Biology.MonotypicAlignmentWanted

open MathlibExt.Biology.Phylogenetics.JukesCantor

/-- A rooted binary topology with taxa at its leaves. -/
inductive Topology (S : Type*) where
  | leaf : S → Topology S
  | node : Topology S → Topology S → Topology S

/-- Leaf labels, retaining multiplicities. -/
def leafLabels {S : Type*} : Topology S → Multiset S
  | .leaf s => {s}
  | .node l r => leafLabels l + leafLabels r

/-- Every taxon labels exactly one leaf. -/
def WellFormed {S : Type*} [Fintype S] (T : Topology S) : Prop :=
  leafLabels T = (Finset.univ : Finset S).val

/-- The open range of total substitution probabilities on an edge. -/
abbrev EdgeProbability := {p : ℝ // 0 < p ∧ p < 3 / 4}

/-- Edge parameters, with one substitution probability for each child edge. -/
def Parameters {S : Type*} : Topology S → Type
  | .leaf _ => PUnit
  | .node l r => (EdgeProbability × Parameters l) × (EdgeProbability × Parameters r)

/-- Parameterizing the existing JC kernel by total substitution probability gives probability
`1 - p` of no change and probability `p / 3` of each other nucleotide. -/
theorem jcProb_jcDistance (p : EdgeProbability) (a b : Fin 4) :
    jcProb 1 (jcDistance p) a b = if a = b then 1 - (p : ℝ) else (p : ℝ) / 3 := by
  have hp : 0 < 1 - 4 / 3 * (p : ℝ) := by linarith [p.property.2]
  have he : Real.exp (-4 * 1 * jcDistance (p : ℝ) / 3) = 1 - 4 / 3 * (p : ℝ) := by
    simp only [jcDistance]
    rw [show -4 * 1 * (-(3 / 4) * Real.log (1 - 4 / 3 * (p : ℝ))) / 3 =
      Real.log (1 - 4 / 3 * (p : ℝ)) by ring, Real.exp_log hp]
  simp only [jcProb, he]
  split_ifs <;> ring

/-- Conditional site likelihood. A gap contributes weight one for every state, so the sums
over child states marginalize missing nucleotides as well as internal states. -/
noncomputable def partialLikelihood {S : Type*} (obs : S → Option (Fin 4)) :
    (T : Topology S) → Parameters T → Fin 4 → ℝ
  | .leaf s, _, a =>
      match obs s with
      | none => 1
      | some b => if a = b then 1 else 0
  | .node l r, θ, a =>
      (∑ b : Fin 4, jcProb 1 (jcDistance θ.1.1) a b * partialLikelihood obs l θ.1.2 b) *
        (∑ b : Fin 4, jcProb 1 (jcDistance θ.2.1) a b * partialLikelihood obs r θ.2.2 b)

/-- Alignment likelihood with uniform root states and independent sites sharing the same
edge parameters. `none` denotes a gap. -/
noncomputable def likelihood {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (T : Topology S) (θ : Parameters T) : ℝ :=
  ∏ i, ∑ a : Fin 4, (1 / 4 : ℝ) * partialLikelihood (A i) T θ a

/-- The supremum over the open JC parameter space; attainment is not required. -/
noncomputable def mlLikelihood {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4))
    (T : Topology S) : ℝ :=
  sSup (Set.range (likelihood A T))

/-- Every site has an observed nucleotide, and all its observed nucleotides agree. -/
def Monotypic {S : Type*} {R : ℕ} (A : Fin R → S → Option (Fin 4)) : Prop :=
  ∀ i, ∃ a : Fin 4, (∃ s, A i s = some a) ∧ ∀ s, A i s = none ∨ A i s = some a

/-- For a monotypic alignment of `R` sites on a finite taxon set, every rooted binary topology
has optimized Jukes–Cantor likelihood `(1/4)^R` and is therefore maximum-likelihood optimal
among all rooted binary topologies on the same taxa. Gaps are treated as missing data, sites
are independent with shared edge parameters, and substitution probabilities lie in `(0, 3/4)`.
The optimization is a supremum, which need not be attained.

Source: T. Warnow, "Standard maximum likelihood analyses of alignments with gaps can be
statistically inconsistent", PLoS Currents: Tree of Life (2012), Lemma 1 and Theorem 1,
https://doi.org/10.1371/currents.RRN1308. -/
public theorem_wanted monotypic_ml_optimal (S : Type*) [Fintype S] (R : ℕ)
    (A : Fin R → S → Option (Fin 4)) (hA : Monotypic A)
    (T : Topology S) (hT : WellFormed T) :
    mlLikelihood A T = (1 / 4 : ℝ) ^ R ∧
      ∀ U : Topology S, WellFormed U → mlLikelihood A U ≤ mlLikelihood A T

end WantedExt.Biology.MonotypicAlignmentWanted
