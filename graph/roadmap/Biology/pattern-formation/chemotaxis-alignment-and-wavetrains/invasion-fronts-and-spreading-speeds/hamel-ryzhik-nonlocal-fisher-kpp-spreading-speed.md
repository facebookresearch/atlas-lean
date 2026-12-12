# Hamel-Ryzhik theorem on spreading speed and global bounds for the nonlocal Fisher-KPP equation

Solutions of the nonlocal Fisher–KPP equation $u_t = u_{xx} + \mu u(1 - \phi * u)$ are uniformly bounded and spread at the KPP speed $2\sqrt\mu$, even when the constant state $1$ is unstable.

Let $\mu > 0$ and $\phi \in L^1(\mathbb{R})$ with $\phi \ge 0$, $\int \phi = 1$, and $\phi \ge \sigma$ on $(-\sigma, \sigma)$ for some $\sigma > 0$. Consider $u_t = u_{xx} + \mu u(1 - \phi * u)$ on $\mathbb{R}$ with $u_0 \in L^\infty(\mathbb{R})$, $u_0 \ge 0$.

**Theorem (Hamel–Ryzhik 2014).** Under the hypotheses above $\sup_{t \ge 0, x \in \mathbb{R}} u(t, x) < \infty$, and if moreover $u_0$ is compactly supported and not identically zero then for every $\varepsilon \in (0, 2\sqrt\mu)$

$$
\lim_{t \to \infty} \sup_{\lvert x\rvert \ge (2\sqrt\mu + \varepsilon)t} u(t, x) = 0, \qquad \liminf_{t \to \infty} \inf_{\lvert x\rvert \le (2\sqrt\mu - \varepsilon)t} u(t, x) > 0 .
$$

The restriction $\varepsilon < 2\sqrt\mu$ makes the inner region nonempty. The comparison principle fails for nonlocal competition, so the bound uses local averages and Harnack-type estimates; behind the front the solution need not converge to $1$.

## Depends on

None.

## Proof depends on

- [Moser parabolic Harnack inequality](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/moser-parabolic-harnack-inequality.md)
- [Kolmogorov–Petrovsky–Piskunov: fronts exist at every speed $c \ge 2\sqrt{rD}$](../../../../Biology/pattern-formation/fisher-kpp-travelling-waves/exists-is-front-of-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nonlocal competition and failure of the comparison principle
2. Uniform L-infinity bound via local averaging and Harnack estimates
3. Spreading at the linear speed and positivity behind the front

## Sources

- [F. Hamel and L. Ryzhik, *On the nonlocal Fisher–KPP equation: steady states, spreading speed and global bounds*, Nonlinearity 27 (2014), 2735-2753](https://doi.org/10.1088/0951-7715/27/11/2735)
