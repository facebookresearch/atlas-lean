# Consistent tree reconstruction under indels

This page asks whether the topology of a fixed finite phylogeny can be recovered from the leaf sequences alone, without a given alignment. Sequences evolve by substitutions, insertions and deletions, and the root sequence grows long.

**Setting.** Sequences evolve on an $n$-leaf rooted binary tree under the two-state substitution–insertion–deletion process of [the state-deviation correlation model](expected-state-deviation-correlation-under-an-indel-process.md). Each edge $e$ has an evolutionary time $t_e$ between its endpoints. Along each edge every site flips at rate $\nu_e$ and is deleted at rate $\mu_e$, and new uniform sites are inserted at rate $\lambda_e$. $k_r$ denotes the root sequence length. The reconstruction problem asks for the tree topology from the leaf sequences alone, without a given alignment.

**Theorem.** If $0<t_e,\nu_e,\lambda_e,\mu_e<\infty$ for every edge, then some procedure returns the correct tree from the leaf sequences with failure probability tending to $0$ as $k_r\to\infty$. No ultrametric or clock assumption is needed.

## Depends on

- [Expected state-deviation correlation under an indel process](expected-state-deviation-correlation-under-an-indel-process.md)

## Proof depends on

- [Expected state-deviation correlation under an indel process](expected-state-deviation-correlation-under-an-indel-process.md)
- [Polynomial sequence length: two-state clock case](polynomial-sequence-length-two-state-clock-case.md)

## Sources

- Constantinos Daskalakis and Sebastien Roch, "Alignment-free phylogenetic reconstruction: sample complexity via a branching process analysis", arXiv:1109.5002 (2011), Section 1.2, Theorem 1, <https://doi.org/10.48550/arXiv.1109.5002>. Published version: The Annals of Applied Probability 23(2) (2013), 693–721, <https://doi.org/10.1214/12-aap852>; the locator above refers to the arXiv version.
