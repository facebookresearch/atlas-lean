# Every finite group has a composition series

Every finite group $G$ has a composition series: a chain $1 = s_0 \trianglelefteq s_1 \trianglelefteq \cdots \trianglelefteq s_m = G$ of subgroups in which each $s_i$ is normal in $s_{i+1}$ and each quotient $s_{i+1}/s_i$ is a simple group. The trivial group has the composition series of length $m = 0$.

The proof chooses a maximal proper normal subgroup $N$ of a nontrivial $G$ and continues with $N$, by induction on $|G|$. The quotient $G/N$ is simple: if $\bar K$ were a normal subgroup of $G/N$ other than $1$ and $G/N$, its preimage $K$ under the quotient map $\pi\colon G \to G/N$ would be a subgroup with $N < K < G$, by the correspondence theorem, and normal in $G$, because the preimage of a normal subgroup under a homomorphism is normal: for $g \in G$ and $k \in K$, $\pi(gkg^{-1}) = \pi(g)\pi(k)\pi(g)^{-1} \in \bar K$. This contradicts the maximality of $N$.

## Expansion

Statement prerequisites:

- [Finite composition series](../../orders-and-spectra/recognition-of-alternating-groups-by-spectrum/is-composition-series.md), for composition series
- [Simple group](../../group-basics/simple-group.md), for simple quotients

Proof prerequisites:

- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), for the preimage $K$ strictly between $N$ and $G$
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the quotients, with induction on $|G|$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Subnormal Series", p. 87.
- R. Gardner, *Modern Algebra*, lecture slides for Section II.8, Normal and Subnormal Series: Proofs of Theorems (February 1, 2018), <http://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf>, numbered after Section II.8 of T. W. Hungerford, *Algebra*, Theorem II.8.4(i).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the fact that the preimage of a normal subgroup under a homomorphism is normal: [`Subgroup.Normal.comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L979 "Subgroup.Normal.comap").
