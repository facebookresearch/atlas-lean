# Constant Dirichlet data on a bounded smooth set

Let $\Omega\subset\mathbb R^n$ be bounded and open with smooth boundary, where $n\ge1$, and fix $c\in\mathbb R$. Among real functions of class $C^2(\overline\Omega)$ (the function and its derivatives through order two extend continuously to the boundary), the problem

$$
\Delta u=0\quad\text{in }\Omega,\qquad u=c\quad\text{on }\partial\Omega
$$

has precisely the constant solution $u(x)=c$.

## Depends on

- [Has Smooth Boundary](../../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Is Harmonic On](../../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Second derivative along a line](../../../../../potential-theory/maximum-principle-for-harmonic-functions/iterated-fderiv-two-apply-eq-deriv-deriv.md): the constant candidate is smooth, and its restriction to each coordinate line is constant, so every diagonal second derivative vanishes. Its boundary values are $c$.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../../../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): apply uniqueness with zero forcing to the candidate and any other solution with the prescribed constant boundary data.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.3, pp. 101–102](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=104) (bounded open set, smooth boundary and classical regularity up to the boundary); [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (harmonicity).
- Kinnunen, [§4.3, Example 4.10, p. 103](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=106) (constant boundary data), using [Remarks 4.8(1)–(2), pp. 102–103](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=105) for uniqueness.
- Pinned Mathlib proves [harmonicity of a constant on any set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean#L80-L87), the existence input in this example.
