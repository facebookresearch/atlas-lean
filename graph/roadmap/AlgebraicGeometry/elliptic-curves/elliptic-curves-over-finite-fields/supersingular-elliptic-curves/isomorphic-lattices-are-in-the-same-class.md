# Isomorphic lattices in a quaternion algebra lie in the same class

Two lattices with the same right order are isomorphic as right modules over that order exactly when one is a left multiple of the other by an invertible element of the algebra, and likewise on the left.

Let $B$ be a quaternion algebra over $\mathbb Q$. A lattice in $B$ is a finitely generated additive subgroup that spans $B$ over $\mathbb Q$; its left and [right orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/right-order.md) are $\mathcal O_L(I)=\{b\in B:bI\subseteq I\}$ and $\mathcal O_R(I)=\{b\in B:Ib\subseteq I\}$.

- Let $I$ and $J$ be lattices with $\mathcal O_R(I)=\mathcal O_R(J)=\mathcal O$. Then $I$ and $J$ are isomorphic as right $\mathcal O$-modules if and only if $J=\alpha I$ for some $\alpha\in B^\times$.
- Let $I$ and $J$ be lattices with $\mathcal O_L(I)=\mathcal O_L(J)=\mathcal O'$. Then $I$ and $J$ are isomorphic as left $\mathcal O'$-modules if and only if $J=I\beta$ for some $\beta\in B^\times$.

In each case the isomorphism can be taken to be multiplication by the element named: $x\mapsto\alpha x$, respectively $x\mapsto x\beta$.

## Depends on

- [Right Order](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/right-order.md)
- [Is Order](../../../../Algebra/not-yet-classified/order/is-order.md)

## Proof depends on

None.

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Definition 17.3.1, 17.3.2 (the left-hand versions are analogous) and Lemma 17.3.3, equivalence of (i) and (ii) with its proof, p. 272.
