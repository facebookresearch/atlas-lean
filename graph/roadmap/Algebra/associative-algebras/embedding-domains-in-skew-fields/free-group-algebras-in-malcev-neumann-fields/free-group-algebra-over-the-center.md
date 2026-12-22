# A free group algebra over the center of a Malcev–Neumann skew field of fractions

Let $K$ be a skew field, that is, an associative division ring. Let $G$ be a nonabelian group equipped with a bi-invariant total order $<$: if $g<h$, then $pgq<phq$ for all $p,q\in G$. Use the ordinary group ring $K[G]$, so its elements have finite support in $G$ and each group element commutes with every coefficient from $K$.

In the Malcev–Neumann series ring $K((G;<))$, an element is a formal sum $\sum_{g\in G}g a_g$ with $a_g\in K$ whose support is well-ordered by $<$: every nonempty subset of the support has a least element. Addition is coefficientwise, and the coefficient at $s$ in a product with $\sum_h h b_h$ is $\sum_{gh=s}a_g b_h$, with only finitely many nonzero summands for each $s$. This series ring is a skew field. Write $D=K(G)$ for the **smallest division subring** of $K((G;<))$ containing $K[G]$, and $Z=Z(D)$ for the field of elements of $D$ commuting with every element of $D$.

**Sánchez, Theorem 6.** For $F_2$ the free group on two generators, there is an injective unital $Z$-algebra homomorphism

$$
Z[F_2]\ \hookrightarrow\ D.
$$

In other words, there are units $u,v\in D$ such that the reduced group words in $u,v$ and their inverses, including the empty word, are linearly independent over $Z$. The units need not be elements of $G$: the asserted embedding is into the division closure, not into the original group.

## Depends on


- [Bi-invariant strict total orders on a group](../../../../GroupTheory/orderable-groups/isolated-orders-on-free-groups/is-bi-order.md) specifies the order on $G$ used for well-ordered supports. The finite sums form the ordinary group ring `MonoidAlgebra K G`, with no twisting of multiplication or of the coefficient action.
- [Subring containing the identity](../../../rings-and-fields/subring-with-identity.md) gives the ring convention for $K[G]\subseteq D$; the additional closure defining $D$ is inversion of its nonzero elements.
- [Free group](../../../../GroupTheory/free-groups/free-group.md) gives the reduced words indexing the basis of $Z[F_2]$; their multiplication is concatenation followed by cancellation.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) specifies what is needed beyond a free subgroup of units: no nonzero finite $Z$-linear combination of distinct basis words vanishes.
- [Division closure of an embedded group ring](malcev-neumann-division-closure.md)

## Proof depends on


A subgroup is convex if it contains each group element between any two of its members. A convex jump is a strict pair $N\subset H$ of convex subgroups with none strictly between them; the jump is central when $[H,G]\subseteq N$.

- If every convex jump is central, Sánchez finds a subgroup with a nonabelian torsion-free [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md) as a quotient, uses Proposition 9 there to obtain a free group algebra over the prime subfield in the subgroup’s division closure, and uses Lemma 2 to pass to $Z$ in $D$.
- If all convex subgroups are normal but a jump is not central, the conjugation action on the jump quotient yields positive generators of a free monoid via Lemma 12 and lifting to $G$, after which Lemma 3 gives the group algebra in $D$.
- If some convex subgroup is not normal, Lemma 13 supplies a pair generating a free monoid, chosen positive as in its proof, and Lemma 3 gives the required free group algebra.
- [A two-generator quotient with central commutators](central-jump-two-generator-quotient.md)
- [Free monoid in a semidirect product with a scaling action](scaling-semidirect-product-free-monoid.md)
- [A positive free monoid from a nonnormal convex subgroup](positive-monoid-nonnormal-convex-subgroup.md)

## Expansion

Construct the ordinary Malcev–Neumann series ring $K((G;<))$: show that the product of two well-ordered supports is well ordered and that each group element has only finitely many factorizations with one factor from each support. Establish that every nonzero series is invertible. Use the finite-support inclusion $K[G]\hookrightarrow K((G;<))$ and take its division closure to form $D$.

In the central-jump case, use the class-two quotient $A/B$ in Proposition 9 to obtain a free group algebra over the prime subfield of $K$ in $K(A)$, not in the quotient itself. Embed $K(A)$ in $D$ via the inclusion of subgroup series and apply Lemma 2 to extend the coefficient field to $Z$. When all convex subgroups are normal and a jump $(B,L)$ is noncentral, derive the nontrivial scaling action on $L/B$ in $G/B$. Choose a positive conjugating element and take a positive power to reach the scaling range of Lemma 12. Identify the semidirect product, choose the two generators positive, and lift them to $G$, where they still freely generate a monoid. In the nonnormal case the positive pair is obtained directly in $G$ from Lemma 13. In both monoid cases apply Lemma 3 to pass from the positive pair $s,t$ to the units $1+s,1+t$ in $D$. In each case, establish that the family indexed by reduced words, including the empty word, is linearly independent over $Z$ after evaluation at the resulting units. This is the injectivity condition for the induced unital $Z$-algebra map.

## Sources

- Javier Sánchez, *Free group algebras in Malcev–Neumann skew fields of fractions*, *Forum Mathematicum* **26** (2014), no. 2, 443–466, DOI `10.1515/form.2011.170`, Zbl 1309.16012. Locators for [arXiv:1107.2429v1](https://arxiv.org/pdf/1107.2429v1): ambient series and generated division subring pp. 1–2; main-result identification p. 2; ordered groups and convex jumps pp. 2–3; Theorem 6 p. 8 and proof pp. 8–13; Proposition 9 pp. 10–11 and Lemma 2 p. 5; second case pp. 11–12 (Lemma 12 p. 12 and Lemma 3 p. 6); third case pp. 12–13 (Lemma 13) and Lemma 3 p. 6.
