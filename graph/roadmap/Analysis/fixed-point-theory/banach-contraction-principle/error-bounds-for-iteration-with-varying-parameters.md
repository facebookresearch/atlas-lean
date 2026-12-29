# Error bounds for iteration with varying parameters

Let $C$ be a nonempty closed subset of a Banach space and $\Lambda$ a subset of another Banach space. Suppose the maps $K_\mu:C\to C$, $\mu\in\Lambda$, have a [uniform one-step contraction bound](one-step-and-mixed-composition-bounds.md) $0\le\theta<1$. Assume that $\mu\mapsto K_\mu(y)$ is continuous on $\Lambda$ for every $y\in C$. Write $x(\mu)$ for the unique fixed point of $K_\mu$.

Let $(\lambda_n)_{n\ge0}$ be a sequence in $\Lambda$ converging to $\lambda\in\Lambda$. Starting from any $x_0\in C$, set $x_{n+1}=K_{\lambda_n}(x_n)$ for $n\ge0$. The distances from the iterate and the current fixed point to the limiting fixed point are

$$d_n=\|x_n-x(\lambda)\|,\qquad e_n=\|x(\lambda_n)-x(\lambda)\|.$$

For every integer $n\ge0$ the one-step and accumulated errors satisfy

$$d_{n+1}\le\theta d_n+(1+\theta)e_n,$$

$$d_n\le\theta^n d_0+(1+\theta)\sum_{j=1}^{n}\theta^{n-j}e_{j-1}.$$

The sum is empty for $n=0$, and $\theta^0=1$ even when $\theta=0$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Uniform contraction family](one-step-and-mixed-composition-bounds.md)
- [The fixed point of a contracting map](fixed-point.md)

## Proof depends on

- [Banach's fixed-point theorem: existence](fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](fixed-point-unique.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140 (2012). Numbering follows the author’s preliminary version, §9.4, Theorem 9.11, (9.40)–(9.41), p. 268, and the last two displays of its proof, p. 269.
