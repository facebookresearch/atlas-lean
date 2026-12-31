# Stage solutions near the initial state

Let $(A,b,c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md), let $k\ge1$ be an integer, let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be of class $C^k$ and let $(t_0,y_0)\in\mathbb R\times\mathbb R^d$. There are $h_0>0$, $\rho>0$ and functions $g_1,\dots,g_s:(-h_0,h_0)\to\mathbb R^d$ of class $C^k$ with $g_i(0)=y_0$ such that for every $h$ with $|h|<h_0$ the family $(g_1(h),\dots,g_s(h))$ is the only solution of the stage equations for the step $h$ with $|g_i(h)-y_0|<\rho$ for all $i$.

Consequently the step $y_1(h)=y_0+h\sum_ib_if(t_0+c_ih,g_i(h))$ is a function of $h$ of class $C^k$ with $y_1(0)=y_0$. No global Lipschitz condition is needed, but solutions of the stage equations far from $y_0$ are not excluded.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Runge–Kutta stage residual at zero step](runge-kutta-stage-residual-at-zero-step.md)
- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): apply at $(0,G_0)$ with $h$ as parameter and the entire stage tuple as unknown.
- [Product topology on $\mathrm{PiLp}$](../../../../banach-spaces/sequence-spaces/geometry-of-finite-dimensional-p-spaces/euclidean-topology.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): shrink the parameter interval using the preimage of the stage box.
- [Linear maps on finite-dimensional spaces are continuous](../../../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md)
- [Testing an affine map through its linear part](../../../../../Topology/topological-modules/continuity-of-an-affine-map-and-its-linear-part/testing-an-affine-map-through-its-linear-part.md)
- [A continuous affine map is smooth](../../../../calculus-in-normed-spaces/smooth-maps/smoothness-of-affine-maps-and-coordinates/a-continuous-affine-map-is-smooth.md)
- [Regularity of a composite](../../../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md)
- [Testing smoothness in each coordinate](../../../../calculus-in-normed-spaces/smooth-maps/coordinatewise-smoothness-in-finite-products/testing-smoothness-in-each-coordinate.md)
- [Composition of continuously differentiable maps on sets](../../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md)
- [Scalar multiplication of continuously differentiable maps on sets](../../../../calculus-in-normed-spaces/smooth-maps/scalar-multiplication-on-sets.md): the final increment is the step size times the weighted sum.

## Expansion

Check the relation to the cited Lipschitz version and locate a local $C^k$ statement with an exact theorem and page. For the local argument, first fit a product of equal-radius balls inside the stage neighbourhood given by the implicit function theorem. Then restrict the step interval so that the branch stays in that product. Uniqueness is only asserted there.

## Related topics

- [Solvability of the Runge–Kutta stage equations](../solvability-of-the-runge-kutta-stage-equations.md): a global statement for fields that are Lipschitz continuous in the state, with an explicit bound on the step.

## Sources

The main result is derived here. The following source is credited only for the version with a field that is Lipschitz continuous in the state.

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, Theorem 3.8 and the remark after it on the differentiability of the stages in $h$, pp. 36–37. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
