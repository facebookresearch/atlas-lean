# Aeyels theorem: smooth systems are generically observable from 2n+1 output samples

Smooth dynamical systems with a scalar output are generically observable from 2n+1 output samples, where n is the state dimension, in analogy with the Whitney embedding theorem.

Let $M$ be a compact $n$-dimensional smooth manifold, $X$ a smooth vector field on $M$ with flow $\phi_t$, and $h:M\to\mathbb R$ a smooth output. For sampling times $t_1<\dots<t_k$ consider the map $\Phi(x)=\bigl(h(\phi_{t_1}x),\dots,h(\phi_{t_k}x)\bigr)$.

**Theorem (Aeyels, 1981).** Under the hypotheses above, for $k=2n+1$ and generic pairs $(X,h)$ in the Whitney $C^1$ topology, there are sampling times for which $\Phi$ is injective on $M$; moreover the set of such pairs is open and dense in the source's sense:

$$
k=2n+1:\qquad x\ne x'\ \implies\ \Phi(x)\ne\Phi(x')\quad\text{for generic }(X,h).
$$

Injectivity of $\Phi$ means the initial state is determined by finitely many output samples; applied with unknown parameters appended as constant states it gives generic identifiability from finitely many measurements.

## Depends on

None.

## Proof depends on

- [Parametric Sard theorem for real analytic families](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/parametric-sard.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Observability and sampled observability of smooth systems on manifolds.
2. Transversality and genericity in the Whitney topology.
3. Proof that the $2n+1$-sample map is generically injective, avoiding periodic orbits of small period by choice of sampling times.
4. Consequences for parameter identification by state augmentation.

## Sources

- [D. Aeyels, *Generic observability of differentiable systems*, SIAM Journal on Control and Optimization 19(5) (1981), 595-603.](https://doi.org/10.1137/0319037)
