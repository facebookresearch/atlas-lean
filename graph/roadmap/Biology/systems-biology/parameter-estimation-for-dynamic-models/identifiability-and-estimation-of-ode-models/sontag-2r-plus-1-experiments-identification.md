# Sontag theorem: for differential equations with r parameters, 2r+1 generic experiments suffice for identification

For differential equations depending analytically on r unknown parameters, 2r+1 generic experiments already distinguish all parameter values that the full input-output behaviour distinguishes.

Let a family of systems $x'=f(x,u,\theta)$, $y=h(x,\theta)$ depend analytically on $\theta\in\Theta$, an analytic manifold of dimension $r$, with outputs depending analytically on the experiment (an input function from a finite-dimensional analytic family and a sampling time). Assume $\theta$ is identifiable from the full input-output behaviour: distinct parameters give distinct output maps.

**Theorem (Sontag, 2002).** Under the hypotheses above, for generic choices of $2r+1$ experiments $e_1,\dots,e_{2r+1}$, the map $\theta\mapsto\bigl(y(e_1;\theta),\dots,y(e_{2r+1};\theta)\bigr)$ is injective on $\Theta$:

$$
\theta\ne\theta'\ \implies\ \bigl(y(e_i;\theta)\bigr)_{i=1}^{2r+1}\ne\bigl(y(e_i;\theta')\bigr)_{i=1}^{2r+1}\quad\text{for generic }(e_1,\dots,e_{2r+1}).
$$

Generic means outside a set of experiment tuples of measure zero (and meagre) in the analytic experiment family; the count $2r+1$ parallels the Whitney embedding dimension and is sharp in general.

## Depends on

None.

## Proof depends on

- [Parametric Sard theorem for real analytic families](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/parametric-sard.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Identifiability from input-output behaviour and finite experiment sets.
2. Analytic dependence of outputs on parameters and experiments.
3. Parametric transversality: the set of experiments failing to separate a pair of parameters has dimension too small when $2r+1$ experiments are used.
4. Statement for continuous-time and discrete-time systems.

## Sources

- [E. D. Sontag, *For differential equations with r parameters, 2r+1 experiments are enough for identification*, Journal of Nonlinear Science 12(6) (2002), 553-583.](https://doi.org/10.1007/s00332-002-0506-0)
