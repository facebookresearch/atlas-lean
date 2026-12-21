# Resolvent inclusions for the two adjoint products

Let $A$ be a closed densely defined operator on a separable complex Hilbert space. Put $H_0=A^*A$, $H_1=AA^*$ on their natural domains. Write $R_j(z)=(H_j-zI)^{-1}$ when $H_j-zI:D(H_j)\to H$ is bijective with bounded inverse on $H$ (that is, $z$ belongs to its resolvent set), where $H$ denotes the ambient Hilbert space. At every nonzero $z$ in both resolvent sets,

$$z^{-1}\big(A R_0(z) A^*-I\big)\ \subseteq\ R_1(z),\qquad z^{-1}\big(A^* R_1(z) A-I\big)\ \subseteq\ R_0(z).$$

The inclusions mean agreement on the natural domains of the displayed composites, not an assertion that the unbounded outer factors may be applied to all vectors.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The two adjoint products and their zero modes](the-two-adjoint-products-and-their-zero-modes.md): identify the zero spectral subspaces in splitting off the terms where the resolvent acts by $-1/z$.
- [Unitary equivalence off the two nullspaces](unitary-equivalence-off-the-two-nullspaces.md): transport the restriction to the orthogonal complement by the polar isometry.
- [Polar decomposition of a closed densely defined operator](../../spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md): split the target into its zero spectral subspace and its orthogonal complement.
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the resolvent acts on the zero spectral subspace by $-1/z$; on the complement use $s/(s-z)-1=z/(s-z)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.4, Theorem 8.6, (8.50), p. 214, with the decomposition into the zero eigenspace and its complement on p. 215; §2.4, (2.69)–(2.71), p. 83, for the sign of the resolvent.
