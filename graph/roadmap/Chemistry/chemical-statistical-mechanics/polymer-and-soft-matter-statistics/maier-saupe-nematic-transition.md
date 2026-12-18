# Maier-Saupe Mean-Field Nematic Transition

In Maier-Saupe mean-field theory the nematic order parameter $S$ solves a self-consistency equation; the isotropic state $S=0$ is the global free-energy minimizer above $k_BT_c/U\approx 0.2202$, and at $T_c$ the minimizer jumps to $S_c\approx 0.429$, so the isotropic-nematic transition is first order.

Let $U>0$ be the coupling constant and $\beta=1/(k_BT)>0$. Let $P_2(x)=\frac12(3x^2-1)$ and, for $m\in\mathbb{R}$,

$$
Z(m)=\int_0^1 e^{mP_2(x)}\,dx,\qquad \langle P_2\rangle_m=\frac{Z'(m)}{Z(m)} .
$$

A molecule in the mean field $-US\,P_2(\cos\theta)$ has orientational distribution proportional to $e^{\beta USP_2(\cos\theta)}$. The mean-field free energy per molecule, in units of $k_BT$ and relative to the isotropic state, is

$$
g_\beta(S)=\frac{\beta U}{2}S^2-\ln Z(\beta US),\qquad S\in\left[-\tfrac12,1\right].
$$

Then:

1. $S$ is a critical point of $g_\beta$ if and only if it satisfies the self-consistency equation $S=\langle P_2\rangle_{\beta US}$; $S=0$ is always a solution.

2. $g_\beta''(0)=\beta U\big(1-\beta U/5\big)$, so $S=0$ is a strict local minimum for $\beta U<5$ and a strict local maximum for $\beta U>5$.

3. There is a unique $\beta_c$ with $\beta_cU\approx 4.541$, i.e. $k_BT_c/U\approx 0.2202$, such that: for $\beta<\beta_c$ the global minimum of $g_\beta$ is attained only at $S=0$; for $\beta>\beta_c$ it is attained only at some $S_\beta>0$; and at $\beta=\beta_c$ it is attained exactly at $S=0$ and $S=S_c\approx 0.429$.

4. Consequently the equilibrium order parameter jumps discontinuously from $0$ to $S_c$ at $T_c$, and $S_\beta\to 1$ as $\beta\to\infty$.

## Context

The Maier-Saupe theory is the canonical mean-field model of thermotropic nematic liquid crystals and explains why the isotropic-nematic transition is weakly first order. The universal mean-field values $k_BT_c/U\approx 0.2202$ and $S_c\approx 0.43$ remain the reference point for experiments.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating $g_\beta$ gives $g_\beta'(S)=\beta U\big(S-\langle P_2\rangle_{\beta US}\big)$, proving item 1, and $g_\beta''(0)=\beta U-(\beta U)^2\mathrm{Var}_0(P_2)$ with $\mathrm{Var}_0(P_2)=\int_0^1P_2^2\,dx=1/5$ gives item 2. Item 3 reduces to a two-variable analysis: writing $m=\beta US$, the nonzero critical points are parametrized by $m\mapsto(\beta U,S)=(m/\langle P_2\rangle_m,\langle P_2\rangle_m)$, and the transition is where the nematic branch satisfies $g_\beta(S)=0$; a careful study of this curve (convexity properties of $\ln Z$) gives uniqueness, and the numerical values $\beta_cU\approx 4.5415$, $S_c\approx 0.4290$ follow from solving two transcendental equations. Prerequisites: analytic properties of $Z$ (a Dawson-type integral), uniqueness of the positive branch, and a verified numerical root computation.

## Sources

- W. Maier and A. Saupe, Eine einfache molekular-statistische Theorie der nematischen kristallinflussigen Phase. Teil I, Z. Naturforsch. A 14 (1959) 882-889, [doi:10.1515/zna-1959-1005](https://doi.org/10.1515/zna-1959-1005)
