# Zhao's basic reproduction ratio for periodic compartmental models with time delay

For periodic compartmental epidemic models with bounded time delays, the basic reproduction ratio defined as the spectral radius of a periodic next-generation operator satisfies $\operatorname{sign}(R_0-1)=\operatorname{sign}(r(P)-1)$, where $r(P)$ is the spectral radius of the Poincaré map of the linearized delay system.

Let the infected compartments linearized at a $T$-periodic disease-free state satisfy $u'(t)=F(t)u_t-V(t)u(t)$, where $u_t\in C([-\tau,0],\mathbb{R}^n)$, $F(t)$ is a positive $T$-periodic bounded linear map, $-V(t)$ is a cooperative $T$-periodic matrix with evolution family $\Phi(t,s)$ of exponential decay, and $\tau\ge 0$. Define the next-generation operator $L$ on $C_T$ by $(Lv)(t)=\int_0^\infty\Phi(t,t-s)F(t-s)v_{t-s}\,ds$, $R_0=r(L)$, and let $P$ be the Poincaré (period) map of $u'=F(t)u_t-V(t)u$.

**Theorem (Zhao, 2017).** Under the hypotheses above,

$$
R_0-1\ \text{ and }\ r(P)-1\ \text{ have the same sign},
$$

so the disease-free periodic state is locally asymptotically stable if $R_0<1$ and unstable if $R_0>1$, and in applications the threshold extends to global extinction versus uniform persistence.

## Depends on

None.

## Proof depends on

- [Threshold dynamics of compartmental epidemic models in periodic environments](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/threshold-dynamics-in-periodic-environments.md)
- [Stability of periodic linear systems from Floquet multipliers](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Periodic linear delay system, its evolution family and the Poincaré map.
2. Next-generation operator on continuous periodic functions and its spectral radius.
3. Equivalence of the signs of $R_0-1$ and $r(P)-1$ via the family $L_\lambda$.

## Sources

- [X.-Q. Zhao, *Basic Reproduction Ratios for Periodic Compartmental Models with Time Delay*, Journal of Dynamics and Differential Equations 29 (2017), 67-82](https://doi.org/10.1007/s10884-015-9425-2)
