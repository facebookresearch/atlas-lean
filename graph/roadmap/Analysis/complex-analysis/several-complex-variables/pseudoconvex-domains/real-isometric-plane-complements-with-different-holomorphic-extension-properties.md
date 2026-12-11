# Real-isometric plane complements with different holomorphic extension properties

In $\mathbb C^2$ with its usual complex coordinates consider

$$U_1=\mathbb C^2\setminus\mathbb R^2,\qquad U_2=\{(z_1,z_2)\in\mathbb C^2:z_2\ne0\}.$$

Here $\mathbb R^2$ consists of the points with both coordinates real. As subsets of Euclidean $\mathbb R^4$, these domains are carried to one another by a real-linear orthogonal map. But $U_2$ is a domain of holomorphy and $U_1$ is not. Thus real-linear isometries need not preserve the domain-of-holomorphy property.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain here is nonempty, open and connected. A domain $U$ is a domain of holomorphy if there are no nonempty open $V,W$ with $W$ connected, $W\not\subseteq U$, $V\subseteq U\cap W$, such that every holomorphic function on $U$ agrees on $V$ with a holomorphic function on $W$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic functions are complex differentiable; the isometry in the statement is linear only over the real scalars.

## Proof depends on

- [Exists linear Isometry Equiv of inner eq](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/exists-linear-isometry-equiv-of-inner-eq.md): each omitted subspace is spanned by two real coordinate vectors, and a permutation of the real orthonormal basis interchanges the two planes.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): for $U_2$, an extension $F$ of $1/z_2$ on the required overlap would satisfy $z_2F=1$ throughout the connected $W$, which is impossible where $W$ meets $z_2=0$.

## Expansion

Attach a Hartogs continuation argument giving one common extension neighborhood across part of the omitted real plane, as used for the negative classification in Example 2.1.6, p. 52 (the author refers to Exercise 2.1.10, p. 51).

## Related topics

- [Hartogs extension theorem](../hartogs-extension-theorem/hartogs-extension.md): the removed real plane is not compact, so the compact-hole theorem does not give this example directly.
- [Hartogs extension across a subspace of codimension two](../hartogs-extension-theorem/exists-differentiable-on-eq-on-diff-codi.md): this theorem removes a subspace of complex codimension two, not the real plane in $U_1$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=52), v4.5 (December 9, 2026), §2.1, Example 2.1.6, printed p. 52, for both domain classifications and the real orthogonal equivalence; [Definition 2.1.1, p. 47](https://www.jirka.org/scv/scv.pdf#page=47), for the common extension condition. The example refers to the extension problem posed as an exercise in [Exercise 2.1.10, p. 51](https://www.jirka.org/scv/scv.pdf#page=51); its stronger global extension conclusion is not part of this statement.
