# Bound on the two-patch logistic total population

This page asks how large the total population at the coexistence equilibrium can be when two logistic patches are coupled by symmetric dispersal. It also asks where along the curve of equilibria this largest value is reached.

**Model.** After rescaling patch 1 to unit growth rate and carrying capacity, two logistic subpopulations coupled by symmetric dispersal at rate $D\ge0$ satisfy

$$\dot x_1=x_1(1-x_1)+D(x_2-x_1),\qquad \dot x_2=rx_2\Big(1-\frac{x_2}k\Big)+D(x_1-x_2),$$

with relative growth rate $r>0$ and relative carrying capacity $k>0$ of patch 2. Here $x_1$ and $x_2$ are the population sizes in patch 1 and patch 2. For the dispersal rate $D$, $(\bar x_1(D),\bar x_2(D))$ denotes the coexistence equilibrium, which is the equilibrium of the system with $x_1>0$ and $x_2>0$. The curve of equilibria is the set of points $(\bar x_1,\bar x_2)$ that are equilibria of the system for some real value of $D$, negative values included.

**Theorem.** Assume $k\ne1$ (for $k=1$, $(1,1)$ is an equilibrium for every $D$, so $\Omega\equiv1+k$). The total equilibrium population $\Omega(D)=\bar x_1(D)+\bar x_2(D)$ satisfies the bound

$$\Omega(D)\le\Omega^*=\frac12\Big(\sqrt{1+\tfrac{r^2+1}{r}k+k^2}+(1+k)\Big),$$

where $\Omega^*$ is the supremum of $\bar x_1+\bar x_2$ along the curve of equilibria continued to all real $D$; with $k^*(r)=r(3+r)/(1+3r)$, it is attained at some $D^*\in\mathbb R$ (possibly negative) when $k\ne k^*(r)$, and only in the limit $D\to\infty$ when $k=k^*(r)$ (Remark 5); so $\Omega^*$ is a supremum and need not be a value of $\Omega$ on $D\ge0$ (for $r=2$, $k=1/2$, $\Omega$ decreases from $\Omega(0)=1.5$ while $\Omega^*\approx1.541$).

## Expansion

The bound $\Omega^*$ comes from eliminating $D$ between the equilibrium equations, giving an explicit curve of equilibria parametrized by $\bar x_1$, and maximizing $\bar x_1+\bar x_2$ along it.

**Differences from the source.** Theorem 4.4 prints the bound together with "Moreover, this bound is sharp: There exist $D^{*}$ for which $\Omega(D^{*})=\Omega^{*}$." The maximizer is found on the whole ellipse of equilibria, and the proof of Corollary 4.5 gives $D^*=(x_1^2-x_1)/(x_2-x_1)$ at the maximizing point, which is negative when numerator and denominator have opposite signs; on the curve $k=k^*(r)$ the denominator vanishes and no finite $D^*$ exists (the source's Remark 5: $D^*\to\infty$; for $r=2$, $k=10/7$ the maximizing point is $(1.25,1.25)$ and $\Omega^*=2.5=\lim_{D\to\infty}\Omega(D)$). So the page states the bound for $D\ge0$ but claims the value $\Omega^*$ only along the continued curve; the example $r=2$, $k=1/2$ shows the bound is not attained on $D\ge0$ there.

## Sources

- Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep Sardanyés and Daniel Pérez-Palau, "Optimal dispersal and diffusion-enhanced robustness in two-patch metapopulations: origin’s saddle-source nature matters", Theory in Biosciences 143 (2024), 79–95, <https://doi.org/10.1007/s12064-023-00411-2>; numbering as in arXiv:2308.01364: Theorem 4.4 (Section 4).
