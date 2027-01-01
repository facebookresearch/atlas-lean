# Graph patch descent for a proper analytic germ

Let $B\subseteq\mathbb C^n$ be an open ball with $n\ge 1$, and let $X$ be a nonempty analytic subvariety of $B$ with $X\ne B$. After permuting coordinates, there are open sets $V\subseteq\mathbb C^{n-1}$ and $W\subseteq\mathbb C$ with $V\times W\subseteq B$, a holomorphic function $g:V\to W$, and a nonempty analytic subvariety $Y$ of $V$ such that

$$
X\cap(V\times W)=\{(z,g(z)):z\in Y\}.
$$

In particular, a smaller ball about any point of this intersection lies inside the product if its radius is sufficiently small. There $X$ lies in a smooth complex hypersurface and is analytic in its graph coordinates. The full graph over $V$ need not lie in $X$, and the product need not contain the center of $B$.

## Depends on

- [Complex analytic subvariety of an open set](analytic-subvariety-of-an-open-set.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): the relatively closed proper subset $X$ has a boundary point in $X$ since $B$ is connected.
- [The complement of the zero set is dense](../subset-closure-set-of-ne-zero.md): on a ball about this point with local defining equations, one equation is not identically zero and has nonzero germ there.
- [Regularity after a linear change of coordinates](../../rings-of-convergent-power-series/exists-is-regular-in-z1-comap-equiv.md): the translated germ has finite Taylor order.
- [Total order of a holomorphic germ from its partial derivatives](../../holomorphic-functions-of-several-variables-are-a/total-order-of-a-holomorphic-germ-from-its-partial-derivatives.md): some mixed partial in the original coordinates is nonzero at the boundary point.
- [Every nonempty set of natural numbers has a least element](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md): minimize the order of a partial nonzero somewhere on $X$ in the local ball, not on the full zero set of the chosen equation.
- [Holomorphy of complex coordinate derivatives](../../regularity-of-holomorphic-functions-of-several-v/holomorphy-of-complex-coordinate-derivatives.md): omitting the last differentiation gives a holomorphic function vanishing on $X$ in the local ball with a nonzero first partial at the selected point.
- [A holomorphic zero set as a graph in prescribed coordinates](../a-holomorphic-zero-set-as-a-graph-in-prescribed-coordinates.md): solve for the coordinate of that partial.
- [Fréchet derivative of a composition](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the original defining functions restricted to the graph are holomorphic on $V$ and cut out $Y$.

## Sources

Derived here. For the density theorem only:

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.5, Lemma 6.5.10 and its induction proof, p. 187; relative openness immediately after Definition 6.5.5, p. 185 (not read; unverified).
