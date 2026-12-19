# Strict positivity of a Laplace transform

Let $f:\mathbb{R}_{\ge 0}\to\mathbb{R}$ be piecewise continuous, meaning [continuous](../../../../Topology/topological-spaces/continuous-map.md) except at finitely many points of each bounded interval. Suppose that $f(t)\ge 0$ for every $t\ge 0$, and that there exist $0\le a<b<\infty$ with $f(t)>0$ for every $t\in(a,b)$. Let $M\ge 0$ and $c\in\mathbb{R}$ satisfy

$$
|f(t)|\le M e^{ct}\quad\text{for every }t\ge 0.
$$

Then the [one-sided Laplace transform](laplace.md)

$$
G(x)=\int_0^\infty f(t)e^{-tx}\,dt
$$

satisfies $G(x)>0$ for every real $x>c$.

## Depends on

- [The one-sided Laplace transform](laplace.md)
- [Convergence of the Laplace transform under an exponential bound](laplace-convergent-of-norm-le-exp.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Convergence of the Laplace transform under an exponential bound](laplace-convergent-of-norm-le-exp.md)

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, The Annals of Statistics 42(6) (2014), 2469–2493, <https://arxiv.org/abs/1309.5056>: Section 3, proof of Theorem 4, base case.
