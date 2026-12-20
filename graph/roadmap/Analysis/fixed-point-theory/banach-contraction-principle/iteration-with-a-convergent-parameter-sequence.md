# Iteration with a convergent parameter sequence

Let $C$ be a nonempty closed subset of a Banach space and $\Lambda$ a subset of another Banach space. Suppose the maps $K_\mu:C\to C$, $\mu\in\Lambda$, have a [uniform one-step contraction bound](one-step-and-mixed-composition-bounds.md) $0\le\theta<1$. For every fixed $y\in C$, assume that $\mu\mapsto K_\mu(y)$ is continuous on $\Lambda$.

Let $(\lambda_n)_{n\ge0}$ be a sequence in $\Lambda$ converging to $\lambda\in\Lambda$. For any $x_0\in C$, define

$$x_{n+1}=K_{\lambda_n}(x_n)\qquad(n\ge0).$$

Then $x_n\to x(\lambda)$, the unique fixed point of $K_\lambda$. No summability or rate of convergence of $\lambda_n-\lambda$ is required.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Uniform contraction family](one-step-and-mixed-composition-bounds.md)
- [The fixed point of a contracting map](fixed-point.md)

## Proof depends on

- [Continuity from comparison at one fixed point](continuity-from-comparison-at-one-fixed-point.md)
- [Error bounds for iteration with varying parameters](error-bounds-for-iteration-with-varying-parameters.md)
- [Partial sums of the discounted geometric sum converge](../../sequences-and-series/convergence/discounted-geometric-sums/tendsto-sum-range-discounted-geometric-s.md): the initial error term.
- [Boundedness of a convergent sequence](../../sequences-and-series/limits-of-real-sequences/convergent-bounded.md): the fixed-point errors.
- [Tannery's theorem for sums of growing length, with a geometric bound](../../sequences-and-series/convergence/tannery-s-theorem/tendsto-sum-range-of-le-geometric.md): the sum of the weighted fixed-point errors.
- [Squeeze theorem for limits in an order topology](../../sequences-and-series/limits-of-real-sequences/squeeze.md): the distance to the limiting fixed point.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, Theorem 9.11, (9.41), p. 268, and the two error inequalities in its proof, p. 269.
