# Masuda-Takahashi global existence theorem for the Gierer-Meinhardt activator-inhibitor system

The Gierer–Meinhardt activator–inhibitor system with Neumann data has global classical solutions when its exponents satisfy the activator–inhibitor condition $(p-1)/q < r/(s+1)$ together with $(p-1)/r < 2/(N+2)$.

Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with smooth boundary, $d_1, d_2, \mu, \nu > 0$, $\sigma \ge 0$, and exponents $p > 1$, $q > 0$, $r > 0$, $s \ge 0$ satisfying the Gierer–Meinhardt condition $(p-1)/q < r/(s+1)$. Consider $a_t = d_1\Delta a - \mu a + a^p/h^q + \sigma$, $h_t = d_2\Delta h - \nu h + a^r/h^s$ in $\Omega \times (0, \infty)$ with $\partial_\nu a = \partial_\nu h = 0$ and continuous initial data $a_0 \ge 0$, $h_0 > 0$ on $\overline{\Omega}$, with $a_0 \not\equiv 0$ if $\sigma = 0$. Let $T_{\max}$ be the maximal existence time of the classical solution, which satisfies $a > 0$ and $h > 0$ for $t > 0$.

**Theorem (Masuda–Takahashi 1987).** Under the hypotheses above,

$$
\frac{p-1}{r} < \frac{2}{N+2} \quad \Longrightarrow \quad T_{\max} = \infty .
$$

The coupling condition $(p-1)/q < r/(s+1)$ cannot be dropped: for $N = 1$, $p = 2$, $q = 1/100$, $r = 4$, $s = 0$, $\mu = \nu = 1$, $\sigma = 0$ and large spatially constant data the activator blows up in finite time although $(p-1)/r < 2/3$. The proof bounds integrals of the form $\int_\Omega a^\gamma h^{-\beta}\,dx$, using the lower bound $h \ge \min h_0\,e^{-\nu t}$, and bootstraps to uniform bounds on finite time intervals.

## Depends on

None.

## Proof depends on

- [Analytic semigroup generation by smooth uniformly elliptic Dirichlet operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/elliptic-operator-generates-analytic-semigroup.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local well-posedness, positivity and the continuation criterion
2. Lower bound for the inhibitor and integral estimates for mixed activator–inhibitor functionals under the coupling condition
3. Bootstrap from integral to uniform bounds under the exponent condition

## Sources

- [K. Masuda and K. Takahashi, *Reaction-diffusion systems in the Gierer-Meinhardt theory of biological pattern formation*, Japan J. Appl. Math. 4 (1987), 47-58](https://doi.org/10.1007/BF03167754)
