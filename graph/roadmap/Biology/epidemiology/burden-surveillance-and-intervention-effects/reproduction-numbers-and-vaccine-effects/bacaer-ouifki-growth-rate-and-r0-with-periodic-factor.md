# Bacaër–Ouifki relation between growth rate and R0 for periodic population models

For linear epidemic models whose transmission is multiplied by a periodic factor, the Floquet growth rate $r$ and the periodic basic reproduction number $R_0$ satisfy $\operatorname{sign}r=\operatorname{sign}(R_0-1)$, and $R_0$ differs from its time-averaged approximation only at second order in the forcing amplitude.

Let $x'=(\,(1+\varepsilon p(t))F-V\,)x$ on $\mathbb{R}^n$, where $F\ge 0$ is entrywise nonnegative, $V$ is a nonsingular M-matrix, $V^{-1}F$ is irreducible, $p$ is continuous and $T$-periodic with mean zero, and $|\varepsilon|\,\|p\|_\infty<1$. Let $r(\varepsilon)$ be the Floquet exponent (principal Lyapunov exponent) of this periodic system, $R_0(\varepsilon)$ the spectral radius of the associated next-generation operator on continuous $T$-periodic functions, and $\bar R_0=\rho(V^{-1}F)$ its value at $\varepsilon=0$.

**Theorem (Bacaër and Ouifki, 2007).** Under the hypotheses above,

$$
\operatorname{sign}r(\varepsilon)=\operatorname{sign}\bigl(R_0(\varepsilon)-1\bigr),\qquad R_0(\varepsilon)=\bar R_0+\varepsilon^2R_2+O(\varepsilon^3),
$$

with an explicit second-order coefficient $R_2$ computed from the Fourier coefficients of $p$ and the matrices $F$, $V$, so the time-average approximation $\bar R_0$ is exact to first order but generally biased at second order; the growth rate has an analogous expansion $r(\varepsilon)=\bar r+\varepsilon^2r_2+O(\varepsilon^3)$.

## Depends on

None.

## Proof depends on

- [Stability of periodic linear systems from Floquet multipliers](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
- [Threshold dynamics of compartmental epidemic models in periodic environments](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/threshold-dynamics-in-periodic-environments.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear periodic epidemic system, its Floquet exponent and the periodic next-generation operator.
2. Proof that $r$ and $R_0-1$ have the same sign through the family of operators with eigenvalue parameter.
3. Perturbation expansion of $R_0$ and $r$ in the forcing amplitude.

## Sources

- [N. Bacaër and R. Ouifki, *Growth rate and basic reproduction number for population models with a simple periodic factor*, Mathematical Biosciences 210 (2007), 647-658](https://doi.org/10.1016/j.mbs.2007.07.005)
