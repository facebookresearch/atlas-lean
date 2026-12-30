# A free group algebra over the center of a Malcev–Neumann skew field of fractions

Let $K$ be a skew field, that is, an associative division ring. Let $G$ be a nonabelian group equipped with a bi-invariant total order $<$: if $g<h$, then $pgq<phq$ for all $p,q\in G$. Use the ordinary group ring $K[G]$, so its elements have finite support in $G$ and each group element commutes with every coefficient from $K$.

In the Malcev–Neumann series ring $K((G;<))$, an element is a formal sum $\sum_{g\in G}g a_g$ with $a_g\in K$ whose support is well-ordered by $<$: every nonempty subset of the support has a least element. Addition is coefficientwise, and the coefficient at $s$ in a product with $\sum_h h b_h$ is $\sum_{gh=s}a_g b_h$, with only finitely many nonzero summands for each $s$. This series ring is a skew field. Write $D=K(G)$ for the **smallest division subring** of $K((G;<))$ containing $K[G]$, and $Z=Z(D)$ for the field of elements of $D$ commuting with every element of $D$.

**Sánchez, Theorem 6.** For $F_2$ the free group on two generators, there is an injective unital $Z$-algebra homomorphism

$$
Z[F_2]\ \hookrightarrow\ D.
$$

In other words, there are units $u,v\in D$ such that the reduced group words in $u,v$ and their inverses, including the empty word, are linearly independent over $Z$. The units need not be elements of $G$: the asserted embedding is into the division closure, not into the original group.

## Depends on

- [Bi-invariant strict total orders on a group](../../../../GroupTheory/orderable-groups/isolated-orders-on-free-groups/is-bi-order.md)
- [Subring containing the identity](../../../rings-and-fields/subring-with-identity.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Division closure of an embedded group ring](malcev-neumann-division-closure.md)

## Proof depends on

A subgroup is convex if it contains each group element between any two of its members. A convex jump is a strict pair $N\subset H$ of convex subgroups with none strictly between them; the jump is central when $[H,G]\subseteq N$.

- [Finite antidiagonals for an order-preserving and reflecting operation](../../../../SetTheory/sets-functions-relations/antidiagonals-for-scalar-multiplication/finite-antidiagonals-for-an-order-preserving-and-reflecting-operation.md), for the finitely many factorizations of $s$ with one factor in each support.
- [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [A two-generator quotient with central commutators](central-jump-two-generator-quotient.md)
- [Free monoid in a semidirect product with a scaling action](scaling-semidirect-product-free-monoid.md)
- [A positive free monoid from a nonnormal convex subgroup](positive-monoid-nonnormal-convex-subgroup.md)

## Expansion

- Well-ordering of the product of two well-ordered supports.
- Invertibility of nonzero series and the finite-support embedding of $K[G]$.
- A free group algebra over the prime subfield in $K(A)$ for a subgroup $A$ with a nonabelian torsion-free nilpotent quotient of class two.
- The inclusion of the subgroup division closure in $D$ and extension of coefficients to $Z$.
- A positive free monoid in $G$ for a noncentral jump with all convex subgroups normal.
- A positive free monoid in $G$ when some convex subgroup is not normal.
- Linear independence over $Z$ of the reduced words in $1+s,1+t$ for positive free monoid generators $s,t$.

## Sources

- Javier Sánchez, *Free group algebras in Malcev–Neumann skew fields of fractions*, *Forum Mathematicum* **26** (2014), no. 2, 443–466, DOI `10.1515/form.2011.170`, Zbl 1309.16012. Locators for [arXiv:1107.2429v1](https://arxiv.org/pdf/1107.2429v1): ambient series and generated division subring pp. 1–2; main-result identification p. 2; ordered groups and convex jumps pp. 2–3; Theorem 6 p. 8 and proof pp. 8–13; Proposition 9 pp. 10–11 and Lemma 2 p. 5; second case pp. 11–12 (Lemma 12 p. 12 and Lemma 3 p. 6); third case pp. 12–13 (Lemma 13) and Lemma 3 p. 6.
