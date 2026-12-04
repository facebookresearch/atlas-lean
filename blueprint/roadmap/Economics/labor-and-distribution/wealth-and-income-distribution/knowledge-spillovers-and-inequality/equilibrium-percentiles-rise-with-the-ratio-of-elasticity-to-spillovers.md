
# Equilibrium percentiles rise with the ratio of elasticity to spillovers

In the [growth model with copying from leaders](growth-with-copying-from-leaders.md), let $\beta > 0$ and $\varepsilon \in (0, 1)$, and put $a = \varepsilon/\beta$. Then:

1. there is a unique $z_m \in (0, 1)$ with $a \int_{z_m}^1 z^{-1 - a}/\alpha(z)\, dz = 1$, so the equilibrium conditions on $(z_m, h)$ have exactly one solution;
2. for every $p \in [0, 1)$, the percentile $z^p$ depends on $(\varepsilon, \beta)$ only through $a$ and is strictly increasing in $a$;
3. consequently, for fixed $\varepsilon$, every percentile $z^p$, and in particular the lower end $z_m$ of the support, is strictly decreasing in $\beta$: stronger spillovers raise inequality; and for fixed $\beta$, every percentile is strictly increasing in $\varepsilon$.

## Depends on

- [Growth with copying from leaders](growth-with-copying-from-leaders.md)

## Proof depends on

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the function $\Phi(a, z) = a \int_z^1 s^{-1 - a}/\alpha(s)\, ds$ on $(0, \infty) \times (0, 1]$ is continuous, strictly decreasing in $z$ with $\Phi(a, 1) = 0$, and tends to $\infty$ as $z \to 0$ because $\alpha$ is bounded, which gives item 1 and, for each $p$, a unique $z^p$ with $\Phi(a, z^p) = 1 - p$ (proof obligation);
- $\Phi$ is strictly increasing in $a$, because $\partial_a\bigl(a\, s^{-1 - a}\bigr) = s^{-1 - a}(1 - a \ln s) > 0$ for $s \in (0, 1)$; with the strict decrease in $z$, the solution $z^p$ of $\Phi(a, z) = 1 - p$ strictly increases with $a$ (proof obligation);
- item 3 follows because $a = \varepsilon/\beta$ is strictly decreasing in $\beta$ and strictly increasing in $\varepsilon$ (proof obligation).

## Sources
- J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", *American Economic Review* 92(5):1290–1307, 2002, <https://doi.org/10.1257/000282802762024511> (version read: the typeset journal article): Section IV.A, (21) and (22), the comparative statics $\partial z^p/\partial(\varepsilon/\beta) = -\Phi_1/\Phi_2 > 0$, Proposition 1 (aggregate spillovers raise inequality) and Proposition 3 (inequality falls as $\varepsilon$ rises), pp. 1295–1296. The source's Proposition 3 also states that growth falls as $\varepsilon$ rises; this page states only the claim about the distribution.
