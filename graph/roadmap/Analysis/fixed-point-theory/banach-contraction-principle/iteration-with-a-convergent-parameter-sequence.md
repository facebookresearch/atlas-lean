# Iteration with a convergent parameter sequence

Let $C$ be a nonempty closed subset of a Banach space, $\Lambda$ a subset of a Banach space and $K_\lambda:C\to C$ a family indexed by $\lambda\in\Lambda$.

Suppose the family $K_\lambda$ has a uniform one-step contraction bound $\theta$ and depends continuously on the parameter at each fixed state. If $\lambda_n\to\lambda$ in $\Lambda$, then from every $x_0\in C$ the iteration

$$x_{n+1}=K_{\lambda_n}(x_n)$$

converges to the fixed point $x(\lambda)$ of the limiting map. No summability or rate of convergence of $\lambda_n-\lambda$ is required. In the proof, with $d_n=\|x_n-x(\lambda)\|$ and $e_n=\|x(\lambda_n)-x(\lambda)\|$, the error bound is $d_{n+1}\le\theta d_n+(1+\theta)e_n$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Uniform contraction family](one-step-and-mixed-composition-bounds.md)
- [The fixed point of a contracting map](fixed-point.md)

## Proof depends on

- [Continuity from comparison at one fixed point](continuity-from-comparison-at-one-fixed-point.md)
- [Partial sums of the discounted geometric sum converge](../../sequences-and-series/convergence/numerical-series/discounted-geometric-sums/tendsto-sum-range-discounted-geometric-s.md)

## Expansion

Attach the finite-prefix/tail proof that the weighted geometric error sum tends to zero. This last limit is posed as an exercise in the proof of Theorem 9.11, §9.4, p. 269 (the instruction following the displayed sum); the moving-iteration conclusion itself is stated in (9.41), p. 268.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, Theorem 9.11, (9.41), p. 268, and the two error inequalities in its proof, p. 269.
