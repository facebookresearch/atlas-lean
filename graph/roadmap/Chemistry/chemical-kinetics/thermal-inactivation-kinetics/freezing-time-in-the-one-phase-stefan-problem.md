# Freezing time in the one-phase Stefan problem

Read for freezing instead of melting, the Neumann solution of the one-phase Stefan problem has a front that advances like the square root of time. For small Stefan numbers, the time at which this front reaches a given depth is close to the time that a linear temperature profile in the solid would give.

**Setting.** A liquid at its melting temperature $T_m$ fills the half-space $x>0$. For $t>0$ the face $x=0$ is held at a temperature $T_0<T_m$. The solid phase occupies $0<x<s(t)$ and has constant density $\rho>0$, specific heat $c>0$ and thermal conductivity $k>0$, with diffusivity $\alpha=k/(\rho c)$; the latent heat of fusion per unit mass is $L>0$, and the liquid stays at $T_m$. The Stefan number is $\mathrm{St}=c(T_m-T_0)/L>0$. Let $\lambda>0$ be the number that the page on the [Neumann similarity solution](../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md) gives for this Stefan number.

**Theorem.**

1. The front $s(t)=2\lambda\sqrt{\alpha t}$ and the temperature

$$
T(x,t)=T_0+(T_m-T_0)\,\frac{\operatorname{erf}\bigl(x/(2\sqrt{\alpha t})\bigr)}{\operatorname{erf}(\lambda)}\qquad(0\le x\le s(t),\ t>0)
$$

satisfy the heat equation $T_t=\alpha T_{xx}$ for $0<x<s(t)$, the boundary conditions $T(0,t)=T_0$ and $T(s(t),t)=T_m$, the Stefan condition for freezing $\rho L\,s'(t)=k\,T_x(s(t),t)$ for $t>0$, and $s(t)\to0$ as $t\to0$.
2. This front reaches the depth $X>0$ at the time $X^2/(4\alpha\lambda^2)$.
3. As $\mathrm{St}\to0$, $\lambda^2/(\mathrm{St}/2)\to1$. So for small Stefan numbers the time in item 2 is asymptotic to $\rho L X^2/\bigl(2k(T_m-T_0)\bigr)$.

The theorem states that this pair solves the freezing problem; uniqueness of the solution is a separate result.

## Depends on

- [Neumann similarity solution of the one-phase Stefan problem](../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md), for $\lambda$

## Proof depends on

- [Neumann similarity solution of the one-phase Stefan problem](../../../Analysis/partial-differential-equations/one-phase-stefan-problem/neumann-similarity-solution-of-the-one-phase-stefan-problem.md), for the solution of the melting problem

## Related results

- [Minimum freezing time from a latent-energy account](minimum-freezing-time-from-a-latent-energy-account.md): a lower bound for a lumped sample, without a moving front.

## Expansion

A good expansion starts by finding a source that treats freezing with this solution, and by comparing the statement with it at an exact place. It then has a page for the correspondence between the melting and the freezing problem, and one for the behaviour of $\lambda$ for small Stefan numbers.

## Sources

- The three items are derived here from the page on the Neumann similarity solution.
- OpenStax, *University Physics Volume 2*, Section 1.5, phase changes and latent heat, <https://openstax.org/books/university-physics-volume-2/pages/1-5-phase-changes>, for latent heat (not read; unverified).
