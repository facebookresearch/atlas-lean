# Gyllenberg-Webb theorem on a nonlinear size-structured tumour model with proliferating and quiescent cells

A size-structured tumour model with proliferating and quiescent cells, whose transition rates depend on total population size, yields saturating, Gompertz-like growth with an increasing quiescent fraction.

Let $p(t, x)$ and $q(t, x)$ be the size densities of proliferating and quiescent cells, $x \in [0, \infty)$, with $p_t + (g(x)p)_x = -(\mu(x) + b(x) + r_0(N))p + r_1(N)q + B[p]$, where $B[p]$ is the birth term from division of cells of size $2x$, $q_t = -(\mu_q(x) + r_1(N))q + r_0(N)p$, where $N(t) = \int (p + q)\,dx$, $g, \mu, b, \mu_q$ are as in the source, $r_0$ is nondecreasing and $r_1$ nonincreasing in $N$.

**Theorem (Gyllenberg–Webb 1990).** Under the hypotheses above the problem is well posed in $L^1$ with nonnegative solutions, and if $r_0(N) \to \infty$ or $r_1(N) \to 0$ as $N \to \infty$ (under the remaining conditions of the source) the proliferating fraction tends to zero along any unbounded solution, so growth decelerates:

$$
N(t) \to \infty \quad \Longrightarrow \quad \lim_{t \to \infty} \frac{\int p(t, x)\,dx}{N(t)} = 0 \ \text{ and } \ \lim_{t \to \infty} \frac{N'(t)}{N(t)} = 0 ,
$$

while for rate laws with bounded recruitment the total stays bounded; recruitment into quiescence thus gives a mechanistic origin of Gompertz-like saturating tumour growth.

## Depends on

None.

## Proof depends on

- [Analytic semigroup generation by smooth uniformly elliptic Dirichlet operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/elliptic-operator-generates-analytic-semigroup.md)
- [Sharpe–Lotka–Feller renewal theorem](../../../../Biology/population-dynamics/matrix-population-models/tendsto-exp-neg-mul-births.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Size-structured transport equations with population-dependent transitions
2. Semigroup well-posedness and reduction to equations for total populations
3. Asymptotic growth classification and Gompertz-type behaviour

## Sources

- [M. Gyllenberg and G. F. Webb, *A nonlinear structured population model of tumor growth with quiescence*, J. Math. Biol. 28 (1990), 671-694](https://doi.org/10.1007/BF00160231)
