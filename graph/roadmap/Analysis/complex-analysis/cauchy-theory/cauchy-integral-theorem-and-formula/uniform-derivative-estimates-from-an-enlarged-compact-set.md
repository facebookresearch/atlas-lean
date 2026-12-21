# Uniform derivative estimates from an enlarged compact set

Let $K$ be a compact subset of an open set $U\subseteq\mathbb C$. Choose $r>0$ so that the union of the **closed** discs of radius $r$ centered on $K$ lies in $U$:

$$K_r=\bigcup_{a\in K}\{z\in\mathbb C:|z-a|\le r\}\subseteq U.$$

For a holomorphic $h:U\to\mathbb C$ and every nonnegative integer $\ell$,

$$\|h^{(\ell)}\|_K\le \frac{\ell!}{r^\ell}\,\|h\|_{K_r}.$$

Here $h^{(0)}=h$ and the norms are suprema of the modulus on the indicated sets (zero for the empty set). Thus, for holomorphic $f_j$ and $f$, an error at most $\varepsilon$ on $K_r$ gives an error at most $\ell!\varepsilon/r^\ell$ between their $\ell$th derivatives everywhere on $K$. No boundary regularity of $K$ is required.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): holomorphy is required on the open set containing all the closed discs.
- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md): iterate the ordinary complex derivative for positive orders.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the centers constitute one compact set.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): the two norms measure uniform size on different sets.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the closed radius-$r$ disc about zero is compact in the plane.
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md): its product with $K$ is compact.
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): addition sends that product continuously onto $K_r$, so $K_r$ is compact; $|h|$ is continuous there and bounded.
- [Cauchy estimates along a complex line](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le.md): fix $a\in K$. With direction $1$, apply the line estimate at zero to $t\mapsto h(a+rt)$. The closed unit disc maps into $K_r$ and its boundary values are bounded by $\|h\|_{K_r}$. The resulting bound on the diagonal derivative is $\ell!\|h\|_{K_r}$.
- [Iterated Deriv comp line](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): on a complex line the diagonal derivative in direction one is the ordinary iterated derivative. Differentiating $h(a+rt)$ gives a factor $r$ at each step, hence $r^\ell|h^{(\ell)}(a)|\le\ell!\|h\|_{K_r}$. The radius and right side do not depend on $a$. Take the supremum over $K$ and apply the same bound to $h=f_j-f$ for the error estimate.

## Related topics

- [Weierstrass convergence theorem for derivatives](../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): the convergence theorem gives a qualitative conclusion; the estimate above transfers an error on one compact set to a derivative error on a smaller one.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=85), v1.10 (November 5, 2026), §3.4, proof of Theorem 3.4.5, pp. 84–85, including Figure 3.9. The proof uses one common radius, half the distance to the boundary when the ambient open set is proper, and applies the Cauchy estimate to the difference. The arbitrary admissible-radius formulation is posed as an exercise in Exercise 3.4.5 on p. 85. The single-circle estimate for every order is Theorem 3.3.8 on [p. 79](https://www.jirka.org/ca/ca.pdf#page=79).
- Pinned Mathlib: [Cauchy’s estimate at one center](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Liouville.lean#L42-L51) and [first-derivative convergence on a compact set with a closed thickening](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/LocallyUniformLimit.lean#L114-L126). The first estimates a derivative using its own sphere; the second does not give the displayed all-orders error bound.
