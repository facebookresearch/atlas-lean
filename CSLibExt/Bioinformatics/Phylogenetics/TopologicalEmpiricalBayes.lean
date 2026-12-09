/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinPruning
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Ancestral reconstruction integrated over topologies (topological empirical Bayes)

The marginal, or empirical Bayes, reconstruction of an ancestral state at one site computes on a
tree the posterior probability of each state `a` at the ancestral node: the prior probability `π a`
of `a` times the likelihood of the site's data given state `a` at the node, divided by the sum of
these products over all states (Eq. (1) of Hanson-Smith, Kolaczkowski and Thornton 2010, who
attribute the method to Yang, Kumar and Nei 1995). The topological empirical Bayes (TEB) method
averages these posteriors over a finite set of topologies, weighting each topology by its empirical
Bayes posterior probability: its prior probability times the likelihood of the data on it,
normalized over the topologies (Eq. (2) of Hanson-Smith, Kolaczkowski and Thornton). The
reconstructed state is then a state of largest posterior probability
(`AncestralReconstruction.argmaxState`).

## Main definitions

* `tebPosterior tree prior π D d a`: the topological empirical Bayes posterior probability of
  state `a` at the ancestral node for the column `d`, with the topologies `tree u`, their prior
  probabilities `prior u`, the state probabilities `π`, and the data `D` that weight the topologies.

## Main results

* `tebPosterior_unique`: with a single topology, the posterior is the marginal posterior of
  Eq. (1).
* `tebPosterior_column`: when the topologies are weighted by the column itself, the posterior is the
  ratio of Eq. (3) of the source, the form used by Huelsenbeck and Bollback (2001) and by
  Pagel et al. (2004) (not read).

## Implementation notes

Each topology is a `FelsensteinPruning.Tree` rooted at the ancestral node, the most recent common
ancestor of a fixed set of taxa on every topology (Hanson-Smith, Kolaczkowski and Thornton), so the
likelihood of the column given state `a` at the node is `prune d (tree u) a`, and the likelihood
of a site is `likelihood`, with the state probabilities `π` at the root. For a reversible model
with stationary distribution `π`, the likelihood does not depend on where the tree is rooted, and
an ancestral node with three neighbours becomes a root with two children through an edge with the
identity as its transition weights. In the source the transition weights on each topology are the
maximum-likelihood estimates of its branch lengths and model parameters (whence "empirical
Bayes"), and `π` is the model's equilibrium distribution; the definitions take any weights.

The data `D` that weight the topologies are an alignment, one family of leaf weights per site,
and the weight of a topology uses the product of its site likelihoods. The source writes the
weight of a topology as its posterior given the column `d` itself (its Eq. (2)), which is `D`
with a single site whose leaf weights are `d`; `tebPosterior_column` shows that this weighting gives
the source's Eq. (3). With a whole alignment as `D`, the weights are the posterior probabilities of
the topologies given the alignment.

Divisions by zero give `0`: a topology under which the column has likelihood `0` contributes
nothing, and if every topology has prior times likelihood of `D` equal to `0`, the posterior is `0`.

## References

* V. Hanson-Smith, B. Kolaczkowski and J. W. Thornton, *Robustness of ancestral sequence
  reconstruction to phylogenetic uncertainty*, Mol. Biol. Evol. 27(9) (2010), 1988–1999,
  doi:10.1093/molbev/msq081, section "Ancestral State Reconstruction Algorithms", Eqs. (1)–(3);
  the open-access copy at PubMed Central (PMC2922618) was read. Its supplementary note 1, to which
  the article refers for the equivalence of Eqs. (2) and (3) (not read).
* Z. Yang, S. Kumar and M. Nei, *A new method of inference of ancestral nucleotide and amino acid
  sequences*, Genetics 141 (1995), 1641–1650 (not read).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.TopologicalEmpiricalBayes

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning Finset

universe u v w

variable {L : Type u} {S : Type v} {R : Type w} [Semifield R] [Fintype S]
  {T ι : Type*} [Fintype T] [Fintype ι]

/-- **Topological empirical Bayes posterior of an ancestral state.** Given a finite set of
topologies, each a rooted binary tree whose root stands for the ancestral node and whose edges carry
transition weights, a prior probability for each topology, state probabilities `π`, an alignment `D`
(leaf weights at each of its sites) and a column `d` (leaf weights), the posterior probability of
state `a` at the ancestral node is the sum over the topologies `t` of two factors. The first is the
empirical Bayes posterior probability of `t`: its prior probability times the likelihood of `D` on
`t`, the product over the sites of the site likelihoods with root distribution `π`, divided by the
sum of these products over all topologies. The second is the marginal posterior probability of `a`
on `t`: `π a` times the likelihood of `d` given state `a` at the root of `t`, divided by the sum of
these products over all states.

Source: V. Hanson-Smith, B. Kolaczkowski and J. W. Thornton, *Robustness of ancestral sequence
reconstruction to phylogenetic uncertainty*, Mol. Biol. Evol. 27(9) (2010), 1988–1999,
Eqs. (1) and (2). -/
def tebPosterior (tree : T → Tree L S R) (prior : T → R) (π : S → R) (D : ι → L → S → R)
    (d : L → S → R) (a : S) : R :=
  ∑ t, prior t * (∏ k, likelihood (D k) (tree t) π) /
      (∑ t', prior t' * ∏ k, likelihood (D k) (tree t') π) *
    (π a * prune d (tree t) a / ∑ b, π b * prune d (tree t) b)

/-- **Marginal posterior on one topology.** With a single topology `t`, whose prior probability
times the likelihood of the alignment `D` is nonzero, the topological empirical Bayes posterior of
state `a` is the marginal posterior of `a` on `t`: `π a` times the likelihood of the column `d`
given state `a` at the root of `t`, divided by the sum of these products over all states.

Source: V. Hanson-Smith, B. Kolaczkowski and J. W. Thornton, *Robustness of ancestral sequence
reconstruction to phylogenetic uncertainty*, Mol. Biol. Evol. 27(9) (2010), 1988–1999, Eq. (1). -/
theorem tebPosterior_unique [Unique T] (tree : T → Tree L S R) (prior : T → R) (π : S → R)
    (D : ι → L → S → R) (d : L → S → R)
    (h : prior default * ∏ k, likelihood (D k) (tree default) π ≠ 0) (a : S) :
    tebPosterior tree prior π D d a =
      π a * prune d (tree default) a / ∑ b, π b * prune d (tree default) b := by
  simp only [tebPosterior, Fintype.sum_unique, div_self h, one_mul]

/-- **Integrating over topologies with the column's own weights.** When the topologies are weighted
by the column `d` itself, a single site, and the column has nonzero likelihood on every topology,
the topological empirical Bayes posterior of state `a` is the sum over the topologies `t` of the
prior probability of `t` times `π a` times the likelihood of `d` given state `a` at the root of `t`,
divided by the same sum over the topologies and all states.

Source: V. Hanson-Smith, B. Kolaczkowski and J. W. Thornton, *Robustness of ancestral sequence
reconstruction to phylogenetic uncertainty*, Mol. Biol. Evol. 27(9) (2010), 1988–1999,
Eqs. (2) and (3); the source gives Eq. (3) as the form used by Huelsenbeck and Bollback (2001) and
Pagel et al. (2004) (not read).

Source's version: the source states that its Eq. (2) is equivalent to Eq. (3), with a proof in its
supplementary note 1 (not read). -/
theorem tebPosterior_column (tree : T → Tree L S R) (prior : T → R) (π : S → R)
    (d : L → S → R) (h : ∀ t, likelihood d (tree t) π ≠ 0) (a : S) :
    tebPosterior tree prior π (fun _ : Unit => d) d a =
      (∑ t, prior t * (π a * prune d (tree t) a)) /
        ∑ t, ∑ b, prior t * (π b * prune d (tree t) b) := by
  have hl : ∀ t, ∑ b, π b * prune d (tree t) b = likelihood d (tree t) π := fun t =>
    (likelihood_eq_sum_prune d (tree t) π).symm
  have hZ : ∑ t, ∑ b, prior t * (π b * prune d (tree t) b) =
      ∑ t, prior t * likelihood d (tree t) π := by
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum, hl t]
  simp only [tebPosterior, Fintype.prod_unique, hl, hZ, sum_div]
  refine sum_congr rfl fun t _ => ?_
  have ht := h t
  field_simp

end Cslib.Bioinformatics.Phylogenetics.TopologicalEmpiricalBayes
