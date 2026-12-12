# Gold Distribution for Living Polymerization with Slow Initiation

In living polymerization where chains are initiated slowly but never terminate, the chain-length distribution is an explicit mixture of Poisson laws governed by $r = k_p/k_i$; its dispersity never exceeds $11/8$, approaches that bound for very slow initiation, and tends to $1$ as chains grow long.

Model. A fixed number $I_0 \ge 1$ of initiator molecules $I$ react with monomer $M$ by initiation $I + M \to P_1$ with rate constant $k_i > 0$, and chains grow by $P_n + M \to P_{n+1}$ with a length-independent rate constant $k_p > 0$; there is no termination or transfer, so initiator plus chains is the invariant $I_0$. Monomer concentration $[M](t) > 0$ is continuous, and progress is measured by $s(t) = \int_0^t k_i [M](u)\, du$. Each initiator independently starts a chain at an $s$-time $\sigma$ with exponential law of rate $1$, and a chain started at $\sigma$ has, at progress $s \ge \sigma$, length $1 + K$ with $K$ Poisson of mean $r(s - \sigma)$, where $r = k_p/k_i$.

Theorem. At progress $s > 0$ the fraction of initiators converted to chains is $1 - e^{-s}$, and the chain-length distribution among chains is

$$
P_s(n) = \frac{1}{1 - e^{-s}} \int_0^{s} e^{-(s-u)}\, e^{-ru}\frac{(ru)^{n-1}}{(n-1)!}\, du, \qquad n \ge 1,
$$

which for $r > 1$ equals $\dfrac{e^{-s}}{1 - e^{-s}}\, \dfrac{r^{n-1}}{(r-1)^n}\, \dfrac{\gamma(n, (r-1)s)}{(n-1)!}$, with $\gamma$ the lower incomplete gamma function, and for $r = 1$ equals $e^{-s}s^n/(n!\,(1 - e^{-s}))$. The number-average length is

$$
x_n(s) = 1 + r\, \frac{s - 1 + e^{-s}}{1 - e^{-s}},
$$

and the dispersity $D_r(s) = x_w/x_n$ satisfies, for all $r > 0$ and $s > 0$,

$$
1 \le D_r(s) < \frac{11}{8}, \qquad \lim_{s \to \infty} D_r(s) = 1, \qquad \lim_{r \to \infty} \sup_{s > 0} D_r(s) = \frac{11}{8} .
$$

When initiation is instantaneous relative to propagation ($r \to 0$ at fixed $rs$), the distribution reduces to the Poisson law of [Flory Poisson Distribution for Living Polymerization](flory-living-polymerization-poisson.md).

## Context

Gold's analysis explains why living polymerizations with slow initiation still give narrow molecular-weight distributions, the dispersity staying below about $1.375$ however slow the initiation.

## Depends on

- [Flory Poisson Distribution for Living Polymerization](flory-living-polymerization-poisson.md)

## Proof depends on

- [Flory Poisson Distribution for Living Polymerization](flory-living-polymerization-poisson.md)

## Expansion

In the $s$ time scale initiation and propagation both run at constant rates, so the birth time is exponential and, given birth, the added length is Poisson by the linked page; conditioning on birth before $s$ gives the mixture, and the incomplete-gamma form is the integral $\int_0^s e^{-(r-1)u}u^{n-1}du$. With $u = s - \sigma$ conditioned on $u \le s$, the density of $u$ is proportional to $e^{u}$ on $[0,s]$, and $D_r(s) = (1 + 3a + r^2\mathbb{E}u^2)/(1 + a)^2$ with $a = r\mathbb{E}u$. Because the density of $u$ is nondecreasing, $u$ is a mixture of uniform laws on intervals $[c, s]$, which yields $\mathbb{E}u^2 \le \frac43(\mathbb{E}u)^2$ with strict inequality for $s$ finite; then $D_r(s) \le (1 + 3a + \frac43 a^2)/(1 + a)^2 = \frac{11}{8} - \frac{(2a - 6)^2}{96(1+a)^2}$, which is at most $11/8$. The large-$s$ limit uses $\mathbb{E}u = s - 1 + o(1)$ and $\mathrm{Var}\,u \to 1$, and the large-$r$ limit takes $s \to 0$ with $rs \to 6$, where $u$ becomes nearly uniform. Prerequisites are Poisson mixtures, the representation of monotone densities as mixtures of uniforms, and elementary inequalities.

## Sources

- L. Gold, Statistics of polymer molecular size distribution for an invariant number of propagating chains, J. Chem. Phys. 28 (1958), 91-99. [doi:10.1063/1.1744088](https://doi.org/10.1063/1.1744088)
