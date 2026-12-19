# Ancestral graph models are closed under marginalization and conditioning

Maximal ancestral graphs represent DAG models with latent and selection variables: marginalizing or conditioning a maximal ancestral graph yields another one with exactly the induced m-separations.

**Theorem (closure of ancestral graphs).** Let $G$ be a maximal ancestral graph (MAG) on a finite set $V$, with directed, bidirected and undirected edges, and let $L,S\subseteq V$ be disjoint. There is a MAG $G[^{L}_{S}]$ on $V\setminus(L\cup S)$ such that for all disjoint $A,B,C\subseteq V\setminus(L\cup S)$,

$$
A\text{ and }B\text{ are m-separated by }C\text{ in }G[^{L}_{S}]\iff A\text{ and }B\text{ are m-separated by }C\cup S\text{ in }G .
$$

In particular, for a DAG $D$ with latent set $L$ and selection set $S$, the independences of $P_D(x_O\mid x_S)$ implied by d-separation are exactly the m-separations of the MAG $D[^{L}_{S}]$, so ancestral graph models are closed under marginalization and conditioning.

## Expansion

The construction joins $a,b$ in $G[^L_S]$ iff there is an inducing path between them relative to $(L,S)$, and orients the edge using ancestor relations among $a$, $b$ and $S$. Inducing paths characterize pairs not m-separable given sets containing $S$, which gives the separation equivalence. A good expansion adds pages for ancestral and maximal ancestral graphs, m-separation, inducing paths and the edge-marking rules of the construction.

## Depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [Latent projection](../../causal-inference/latent-projection-and-c-components/latent-projection.md)

## Proof depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [Latent projection](../../causal-inference/latent-projection-and-c-components/latent-projection.md)

## Sources

- T. Richardson, P. Spirtes, *Ancestral graph Markov models*, The Annals of Statistics 30(4):962-1030, 2002. Section 4 (marginalizing and conditioning, theorems on preservation of m-separation). <https://doi.org/10.1214/aos/1031689015>
