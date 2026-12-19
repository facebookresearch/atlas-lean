# Symmetric-group transfer for matrix ultraproducts

**Theorem (Alekseev–Thom, Theorem C(3), Section 1, p. 2).** Let $\mathcal U$ and $\mathcal V$ be nonprincipal ultrafilters on the positive integers. Let $(d_n)$ and $(e_n)$ be sequences of positive integers tending to infinity along $\mathcal U$ and $\mathcal V$, respectively. Write $M_k(\mathbb C)$ for the algebra of complex $k\times k$ matrices. Suppose that the tracial ultraproduct of $M_{d_n}(\mathbb C)$ along $\mathcal U$ is elementarily equivalent to that of $M_{e_n}(\mathbb C)$ along $\mathcal V$, with normalized traces on all coordinates. Then the metric ultraproduct of $\operatorname{Sym}(d_n)$ along $\mathcal U$ is elementarily equivalent to the metric ultraproduct of $\operatorname{Sym}(e_n)$ along $\mathcal V$ as a metric group. Here $\operatorname{Sym}(k)$ is the permutation group on $k$ points, with distance given by the fraction of points on which two permutations differ.

## Proof idea

The diagonal-expansion transfer first passes elementary equivalence to the pairs $(M,D)$, where $M$ is either matrix ultraproduct and $D$ is its canonical diagonal, named by the distance predicate from the preceding theorem. In each pair the Weyl group is $\mathcal N_M(D)/\mathcal U(D)$, where $\mathcal N_M(D)$ consists of the unitaries $u$ in $M$ with $uDu^*=D$, and $\mathcal U(D)$ is the unitary group of $D$. Permutation matrices identify this quotient group with the metric ultraproduct of the coordinate permutation groups. The Hamming metric under this identification is half the square of the quotient $2$-metric, which measures the infimum of the ambient tracial $2$-norm distances between representatives of the two cosets. Definability of the normalizer and the metric quotient in the diagonal expansion lets elementary equivalence of the pairs pass to the recovered metric groups.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Proof depends on

- [Elementary equivalence with the canonical diagonal](elementary-equivalence-with-the-canonical-diagonal.md)

## Sources

- V. Alekseev and A. Thom, [The metric theory of tracial matrix algebras does not converge](https://arxiv.org/abs/2611.22822v1), preprint, Section 1, Theorem C(2)–(3) and the paragraph immediately following it, p. 2.
