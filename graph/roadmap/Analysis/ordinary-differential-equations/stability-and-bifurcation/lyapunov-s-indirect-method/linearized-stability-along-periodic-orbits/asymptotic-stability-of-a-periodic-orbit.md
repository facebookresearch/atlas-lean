# Asymptotic stability of a periodic orbit

A nonconstant periodic orbit $\Gamma$ of an autonomous $C^1$ vector field is asymptotically stable if it is stable and has a neighborhood $U$ such that every solution starting at $y\in U$ approaches the orbit in the sense

$$
\lim_{t\to\infty}\operatorname{dist}(\Phi_t(y),\Gamma)=0,
\qquad \operatorname{dist}(z,\Gamma)=\inf_{w\in\Gamma}\|z-w\|.
$$

This does not require convergence with a fixed time parametrization on $\Gamma$.

## Depends on

- [Stability of a periodic orbit as a set](stability-of-a-periodic-orbit-as-a-set.md)
- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=326), AMS Graduate Studies in Mathematics 140, §12.1, p. 315, (12.1) and the paragraph on time parametrization.

## Related topics

- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)
