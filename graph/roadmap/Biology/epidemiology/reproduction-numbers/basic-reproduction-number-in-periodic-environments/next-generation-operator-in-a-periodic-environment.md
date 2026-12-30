# Next-generation operator and reproduction number in a periodic environment

Let $n \ge 1$ and $T > 0$, and let $F, V \colon \mathbb R \to \mathbb R^{n \times n}$ be continuous and $T$-periodic with the following properties.

- $F(t)$ has nonnegative entries: it describes new infections.
- $V(t)$ has nonpositive off-diagonal entries: it describes transitions between infected classes and removal.
- The monodromy matrix $\Phi_{-V}(T)$ of $\dot y = -V(t) y$ has spectral radius less than $1$: without new infections the infected classes die out.

Here $\Phi_A(t)$ is the principal matrix solution at time $0$ of $\dot y = A(t) y$. Let $Y(t, s) = \Phi_{-V}(t) \Phi_{-V}(s)^{-1}$ for $t \ge s$, and let $C_T$ be the Banach space of continuous $T$-periodic functions $\varphi \colon \mathbb R \to \mathbb C^n$ with the maximum norm.

The *next-generation operator* is the bounded linear operator $L \colon C_T \to C_T$,

$$
(L \varphi)(t) = \int_0^\infty Y(t, t - a)\, F(t - a)\, \varphi(t - a)\, da .
$$

If $\varphi(s)$ describes the infected individuals at time $s$, then $F(s) \varphi(s)$ is the rate at which they produce new infections, and $(L \varphi)(t)$ is the distribution at time $t$ of all those infected before time $t$ who are still infected. The *basic reproduction number* of the periodic environment is the spectral radius

$$
\mathcal R_0 = \rho(L) .
$$

For constant $F$ and $V$ it is the [reproduction number](../next-generation-matrix-and-the-basic-reproductio/r0.md) $\rho(F V^{-1})$ of the next-generation matrix.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Basic reproduction number of the next-generation matrix](../next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

A good expansion first finds the locator of the definition in the paper of Wang and Zhao and compares the assumptions with it, then gives pages for the exponential decay of $Y(t, s)$, for the description of $L \varphi$ as the unique $T$-periodic solution of $\dot u = -V(t) u + F(t) \varphi(t)$, and for the case of constant coefficients.

## Sources

- W. Wang and X.-Q. Zhao, *Threshold dynamics for compartmental epidemic models in periodic environments*, J. Dynam. Differential Equations 20 (2008), 699–717, <https://doi.org/10.1007/s10884-008-9111-8> (not read; unverified).
