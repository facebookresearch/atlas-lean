/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.PCSkeleton
public import Mathlib.Order.Minimal

/-! # Uniqueness of the Markov blanket of disease status -/

@[expose] public section

namespace WantedExt.Biology.MarkovBlanketUniquenessWanted

open Cslib.MachineLearning.GraphicalModels MetaMathlibExt.FiniteWeight

/-- A minimal set of variables, excluding `T`, that makes disease status independent of
each remaining variable. Minimality is with respect to inclusion, not cardinality. -/
def IsMarkovBlanket {α : Type*} [Fintype α] {n : ℕ}
    (J : (Fin n → α) → ℝ) (T : Fin n) (M : Finset (Fin n)) : Prop :=
  Minimal (fun S : Finset (Fin n) =>
    T ∉ S ∧ ∀ X : Fin n, X ≠ T → X ∉ S → CondIndep J {T} {X} ↑S) M

/-- In a faithful Bayesian network of finitely many discrete genotype and disease variables,
the minimal Markov blanket of disease status `T` is unique and consists precisely of its
parents, children and other parents of its children, excluding `T` itself.
The joint law is the existing factorized Bayesian-network law `b.joint`.

For every genotype assignment of nonzero marginal probability, the conditional disease law
given all genotypes equals the conditional law given the blanket genotypes. No strict
positivity of the joint law is assumed. Finite nonempty state spaces encode the possible
genotypes and disease states in a common alphabet.

A faithful binary collider `0 → 2 ← 1` witnesses that a SNP can be marginally independent
of disease status and still belong to its unique blanket as a co-parent of an interaction.

Source: B. Han, M. Park and X.-W. Chen, "A Markov blanket-based method for detecting causal
SNPs in GWAS", BMC Bioinformatics 11 (Suppl. 3) (2010), S5, Methods, "Markov Blanket":
Theorem 1 (uniqueness under faithfulness), the description of the blanket as parents,
children and spouses, and the remark that the blanket determines the distribution of `T`,
https://doi.org/10.1186/1471-2105-11-S3-S5. Faithfulness here is the two-sided notion
(conditional independence exactly when d-separated); Definition 1 there, as printed, states
only that every independence entailed by the graph holds in the joint law. The binary
collider witness is not from that source. -/
public theorem_wanted markovBlanket_unique {α : Type*} [Fintype α] [Nonempty α]
    (n : ℕ) (b : BayesNet α n) (T : Fin n) (hfaithful : b.Faithful b.joint) :
    (∀ M : Finset (Fin n), IsMarkovBlanket b.joint T M ↔ M = b.markovBlanket T) ∧
      (∀ x : Fin n → α, marginal b.joint ↑(Finset.univ.erase T) x ≠ 0 →
        b.joint x / marginal b.joint ↑(Finset.univ.erase T) x =
          marginal b.joint ↑(insert T (b.markovBlanket T)) x /
            marginal b.joint ↑(b.markovBlanket T) x) ∧
      (∃ c : BayesNet Bool 3, c.Faithful c.joint ∧
        (∀ i j : Fin 3, c.Edge i j ↔ (i = 0 ∨ i = 1) ∧ j = 2) ∧
        IsMarkovBlanket c.joint 0 (c.markovBlanket 0) ∧
        (1 : Fin 3) ∈ c.markovBlanket 0 ∧ CondIndep c.joint {0} {1} ∅)

end WantedExt.Biology.MarkovBlanketUniquenessWanted
