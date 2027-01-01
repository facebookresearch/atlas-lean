# Unitary conjugacy of internal maximal abelian subalgebras

**Lemma (Alekseev–Thom, Lemma 2.1, Section 2.1, p. 4).** Let $M=\prod_{\mathcal U}(M_{d_n}(\mathbb C),\tau_{d_n})$ be a tracial ultraproduct of complex $d_n\times d_n$ matrix algebras with normalized traces $\tau_{d_n}$, where $\mathcal U$ is a nonprincipal ultrafilter on the positive integers and $d_n$ tends to infinity along $\mathcal U$. For unital $*$-subalgebras $A_n\subseteq M_{d_n}(\mathbb C)$, write $[A_n]_{\mathcal U}$ for their tracial ultraproduct inside $M$. A unital subalgebra of this form is called *internal*. Put $D$ equal to the classes represented by diagonal matrices at each coordinate. Any maximal member of the family of internal abelian subalgebras is a maximal abelian subalgebra of $M$ and is conjugate to $D$ by a unitary in $M$.

## Proof idea

Alekseev–Thom’s Lemma 2.1 gives the identities

$$
Z([A_n]_{\mathcal U})=[Z(A_n)]_{\mathcal U},\qquad [A_n]_{\mathcal U}'=[A_n'\cap M_{d_n}(\mathbb C)]_{\mathcal U},
$$

where $Z$ denotes the center and the commutants are taken in $M$ and in the coordinate matrix algebras, respectively. If $[A_n]_{\mathcal U}$ is abelian, the center identity lets us replace each $A_n$ by its center without changing the ultraproduct. Enlarge each center to a maximal abelian subalgebra of its coordinate matrix algebra. The commutant identity makes the ultraproduct of these enlargements maximal abelian in $M$, since each enlargement is its own commutant in the coordinate algebra. Maximality among internal abelian subalgebras forces this ultraproduct to equal the original subalgebra. The coordinate unitaries that send the enlargements to the ordinary diagonals then give the required conjugating unitary in $M$.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Sources

- V. Alekseev and A. Thom, [The metric theory of tracial matrix algebras does not converge](https://arxiv.org/abs/2611.22822v1), preprint, Section 2.1, Lemma 2.1 and its proof, p. 4.
