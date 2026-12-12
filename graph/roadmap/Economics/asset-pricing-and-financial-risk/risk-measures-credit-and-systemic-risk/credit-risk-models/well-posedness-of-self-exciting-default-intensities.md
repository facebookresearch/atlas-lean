# Well-posedness of self-exciting default intensities

Let $W^*$ and $V$ be independent standard Brownian motions adapted to a filtration $(\mathcal{G}_t)$, let $X$ be the systematic factor $dX_t = -\gamma X_t \, dt + dV_t$, $X_0 = 0$, with $\gamma > 0$, and let $\xi$ be a $(\mathcal{G}_t)$-adapted point process with values in $[0, 1]$ and $\xi_0 = 0$. For a type $p = (\alpha, \bar\lambda, \sigma, \beta^C, \beta^S)$ $\in \mathbb{R}^4_+ \times \mathbb{R}$ and $\lambda_\circ \ge 0$ consider the single-name equation

$$
d\lambda_t = -\alpha(\lambda_t - \bar\lambda) \, dt + \sigma \sqrt{\lambda_t \vee 0} \, dW^*_t + \beta^C \, d\xi_t + \beta^S \lambda_t \, dX_t, \qquad \lambda_0 = \lambda_\circ .
$$

**Theorem.**

1. The single-name equation has a non-negative solution $\lambda$, and $\sup_{t \in [0, T]} E[|\lambda_t|^q] < \infty$ for all $T > 0$ and $q \ge 1$.
2. The solution of the single-name equation is unique.
3. For every $N$, the intensity system of [self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md) has a unique solution, and $\lambda^{N,n}_t \ge 0$ for all $n \in \{1, \dots, N\}$ and $t \ge 0$.

Part 3 follows from parts 1 and 2 by solving the system between consecutive default times of the pool: between defaults the default rate $L^N$ is constant, each intensity solves a single-name equation with $\varepsilon_N \beta^S_{N,n}$ in place of $\beta^S$, and at a default every intensity jumps by $\beta^C_{N,n}/N$; there are at most $N$ defaults.

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md): the intensity system, the default times and the default rate.

## Proof depends on

- Part 3 is the piecing argument given on the page, from parts 1 and 2 (Proposition 3.3 of the source).
- Parts 1 and 2 use the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- Existence for part 1 (Lemma 3.1 of the source, proved in its Section 10): after removing the linear drift and the factor term by an exponential change of variables, the solution is the limit of approximations frozen on the grid $\lfloor tN \rfloor / N$; the approximations satisfy uniform moment bounds from a moment inequality for stochastic integrals and Gronwall's inequality, and form a Cauchy sequence in $L^1$ by a Yamada–Watanabe estimate.
- Pathwise uniqueness for part 2 (Lemma 3.2 of the source): the Yamada–Watanabe argument for equations whose diffusion coefficient is Hölder continuous of order $1/2$, here $\sqrt{\lambda \vee 0}$, combined with the Lipschitz factor term.

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint (differing only in pagination and typographic detail): <https://arxiv.org/abs/1104.1773v3>: Section 3 (equation (3.1), Lemmas 3.1–3.2 and Proposition 3.3 with its proof) and Section 10 (proof of Lemma 3.1).
