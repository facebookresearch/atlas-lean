/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PNat.Basic

/-!
# Genetic pseudo-likelihood of a transmission ancestry

In an outbreak, a sampled case `i` of a finite set `ι` may carry a pathogen sequence, aligned over
a finite set `σ` of positions: at each position it has a symbol of an alphabet `β`, or none where
it cannot be compared. The closest sampled ancestor of `i` in the transmission tree, if `i` has
one, is `α i`, and `κ i ≥ 1` generations of infection separate them. For two sequences `s` and
`t`, `ℓ(s, t)` is the number of positions comparable between them, where both have a symbol, and
`d(s, t)` the number of those at which they differ. With `μ` the probability that a site mutates
in one generation of infection, the genetic pseudo-likelihood of the ancestry of a sequenced case
`i` is

  `Ω¹_i = μ ^ d(s_i, s_j) * (1 - μ) ^ (k * ℓ(s_i, s_j) - d(s_i, s_j))`,

where `j` is the nearest sequenced case of the chain `α i, α (α i), …` above `i` and `k` the
number of generations between `i` and `j`; when `α i` is sequenced, `j = α i` and `k = κ i`.

## Main definitions

* `geneticPseudoLikelihood`: the genetic pseudo-likelihood `Ω¹_i`, with no value when `i` is not
  sequenced or no case above it is.

## Implementation notes

The undocumented `comparableSites` and `differences` are `ℓ` and `d`, and
`differences_le_comparableSites` (undocumented) gives `d ≤ ℓ`; as `k ≥ 1`, the exponent
`k * ℓ - d` is a difference of natural numbers that never truncates. The undocumented
`sequencedAncestor α κ seq n i` moves at most `n` cases up the chain above `i` and returns the
first sequenced case it meets, with the number of generations between it and `i`; the definition
takes `n` to be the number of cases. In a transmission tree no case is above itself, so the cases
above `i` are distinct and fewer than the cases, and the walk reaches all of them. For an `α`
that is not a tree, the chain can come back to `i`: if it meets no other sequenced case first,
`i` is then compared with itself. The undocumented `geneticPseudoLikelihood_eq_some` unfolds the
definition.

## References

* T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson, *Bayesian
  reconstruction of disease outbreaks by combining epidemiologic and genomic data*, PLoS Comput.
  Biol. 10 (2014) e1003457: Methods, "Model notations" and "Genetic pseudo-likelihood", Eq. (6)
  (p. 10), and Table 2 (p. 11).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.GeneticPseudoLikelihood

variable {ι σ β : Type*}

def comparableSites [Fintype σ] (s t : σ → Option β) : ℕ :=
  (Finset.univ.filter fun x => (s x).isSome ∧ (t x).isSome).card

def differences [Fintype σ] [DecidableEq β] (s t : σ → Option β) : ℕ :=
  (Finset.univ.filter fun x => (s x).isSome ∧ (t x).isSome ∧ s x ≠ t x).card

theorem differences_le_comparableSites [Fintype σ] [DecidableEq β] (s t : σ → Option β) :
    differences s t ≤ comparableSites s t :=
  Finset.card_le_card fun _ hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩

def sequencedAncestor (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β)) :
    ℕ → ι → Option (ι × ℕ)
  | 0, _ => none
  | n + 1, i => (α i).bind fun j =>
      if (seq j).isSome then some (j, κ i) else
        (sequencedAncestor α κ seq n j).map fun p => (p.1, κ i + p.2)

/-- **Genetic pseudo-likelihood of a transmission ancestry.** Let `ι` be a finite set of sampled
cases of an outbreak and `σ` a finite set of aligned positions. For a case `i`, let `α i` be its
closest sampled ancestor in the transmission tree (`none` if it has none), `κ i ≥ 1` the number
of generations of infection separating them, and `seq i` its pathogen sequence (`none` if `i` has
not been sequenced), with a symbol of `β` at each position where it can be compared and `none`
at the others. For sequences `s` and `t`, let `ℓ(s, t)` be the number of positions comparable
between them, where both have a symbol, and `d(s, t)` the number of those at which they differ.
For a real `μ`, read as the probability that a site mutates in one generation of infection when
`0 ≤ μ ≤ 1`, the genetic pseudo-likelihood of the ancestry of a sequenced case `i` is

  `Ω¹_i = μ ^ d(s_i, s_j) * (1 - μ) ^ (k * ℓ(s_i, s_j) - d(s_i, s_j))`,

where the case `j` and the number `k` of generations come from the walk up the chain of closest
sampled ancestors from `i`, which looks at most as many cases up as `ι` has: if `α i` is
sequenced, then `j = α i` and `k = κ i`; otherwise `j` and `k'` come from the walk from `α i`,
and `k = κ i + k'`. It has no value (`none`) when `i` is not sequenced or the walk meets no
sequenced case.

The source's version: Jombart et al. define the genetic pseudo-likelihood of case `i` "as the
probability of observing the genetic differences between the sequence `s_i` and the ancestral
sequence `s_{α_i}` with `i` and `α_i` being separated by `κ_i` generations", where `α_i` is "the
index of the most recent sampled ancestor of case `i`", `κ_i ≥ 1`, and `μ` is "one single mutation
rate (μ), measured per site and per generation of infection"; assuming that "all sites
mutate independently" and no reverse mutations, it is
`μ ^ d(s_i, s_{α_i}) (1 - μ) ^ (κ_i × l(s_i, s_{α_i}) - d(s_i, s_{α_i}))`, where `d` gives "the
number of mutations" and `l` "the number of nucleotide positions which can be compared between
the two sequences"; and "if case `α_i` has not been sequenced, we look for another ancestral
sequence by moving up the transmission chain, replacing `κ_i` by the number of generations
between the two compared sequences".

Source: T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson, PLoS Comput.
Biol. 10 (2014) e1003457, Methods, "Model notations" and "Genetic pseudo-likelihood", Eq. (6)
(p. 10), and Table 2 (p. 11). -/
noncomputable def geneticPseudoLikelihood [Fintype ι] [Fintype σ] [DecidableEq β]
    (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β)) (μ : ℝ) (i : ι) :
    Option ℝ :=
  (seq i).bind fun s => (sequencedAncestor α κ seq (Fintype.card ι) i).bind fun p =>
    (seq p.1).map fun t =>
      μ ^ differences s t * (1 - μ) ^ (p.2 * comparableSites s t - differences s t)

theorem geneticPseudoLikelihood_eq_some [Fintype ι] [Fintype σ] [DecidableEq β]
    {α : ι → Option ι} {κ : ι → ℕ+} {seq : ι → Option (σ → Option β)} (μ : ℝ) {i j : ι}
    {k : ℕ} {s t : σ → Option β} (hs : seq i = some s)
    (hj : sequencedAncestor α κ seq (Fintype.card ι) i = some (j, k)) (ht : seq j = some t) :
    geneticPseudoLikelihood α κ seq μ i =
      some (μ ^ differences s t * (1 - μ) ^ (k * comparableSites s t - differences s t)) := by
  simp [geneticPseudoLikelihood, hs, hj, ht]

end Domains.Biology.Epidemiology.GeneticPseudoLikelihood
