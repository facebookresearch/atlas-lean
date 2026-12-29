# Reverse-gelation time under Michaelis–Menten cleavage of crosslinks

Let $k_{cat}>0$, $K_m>0$ and $E>0$ (a constant enzyme concentration), and let $c\colon[0,\infty)\to(0,\infty)$ be differentiable with

$$
c'(t)=-\frac{k_{cat}\,E\,c(t)}{K_m+c(t)},\qquad c(0)=c_0>0,
$$

the [Michaelis–Menten rate](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md) for the concentration of intact crosslinks. Let $f\ge3$ and $\alpha_0\in(0,1]$, and in the [Flory–Stockmayer branching tree model](../network-formation-and-swelling/flory-stockmayer-branching-tree-model.md) with functionality $f$ use at time $t$ the branching probability $\alpha(t)=\alpha_0\,c(t)/c_0$. Let $\alpha_c=1/(f-1)$ be the [gel point](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md).

1. $c$ is strictly decreasing, and $c(t)+K_m\log c(t)=c_0+K_m\log c_0-k_{cat}E\,t$ for all $t\ge0$.
2. If $\alpha_0\le\alpha_c$, then at every time $t\ge0$ the molecule containing a chosen branch unit is finite almost surely.
3. If $\alpha_0>\alpha_c$, let

$$
t_c=\frac{1}{k_{cat}E}\Bigl(K_m\log\frac{\alpha_0}{\alpha_c}+c_0\Bigl(1-\frac{\alpha_c}{\alpha_0}\Bigr)\Bigr).
$$

Then the molecule containing a chosen branch unit is infinite with positive probability at the times $t<t_c$, and finite almost surely at the times $t\ge t_c$.

If $c_0$ is small compared with $K_m$, the time $t_c$ is close to $\frac{K_m}{k_{cat}E}\log\frac{\alpha_0}{\alpha_c}$, which depends on the enzyme constants only through $k_{cat}/K_m$.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Flory–Stockmayer branching tree model of gelation](../network-formation-and-swelling/flory-stockmayer-branching-tree-model.md)
- [Gel point of a branching polymerization](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md)

## Proof depends on

- [Gel point of a branching polymerization](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md)

## Related topics

- [For K > 0 a positive reduced solution passes through every s₀ > 0](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/exists-reduced-solution.md), for the existence of $c$

## Expansion

A good expansion separates the integral of the rate equation from the comparison with the gel point, and states the model assumptions (enzyme not depleted, uniform cleavage, no transport limitation, the fraction of intact crosslinks as the branching probability) as a definition page.

## Sources

- The statement and its proof are derived here.
