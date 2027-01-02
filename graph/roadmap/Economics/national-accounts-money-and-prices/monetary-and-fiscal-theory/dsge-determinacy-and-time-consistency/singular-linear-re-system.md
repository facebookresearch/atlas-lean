# Singular linear rational expectations system

A singular linear rational expectations system is a first-order linear difference system whose lead matrix may be singular, driven by exogenous shocks and by expectational errors that are martingale differences, as in the canonical form used to test existence and uniqueness of stable solutions.

**Setting.** Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{t\ge0},\mathbb{P})$ be a filtered probability space, $\mathbb{E}_t=\mathbb{E}[\cdot\mid\mathcal{F}_t]$, and let $\Gamma_0,\Gamma_1\in\mathbb{R}^{n\times n}$, $\Psi\in\mathbb{R}^{n\times l}$, $\Pi\in\mathbb{R}^{n\times k}$.

**Definition (Canonical singular system).** An adapted process $y_t\in\mathbb{R}^n$ solves the system for an exogenous adapted process $z_t\in\mathbb{R}^l$ if there is an adapted process $\eta_t\in\mathbb{R}^k$ with $\mathbb{E}_{t-1}\eta_t=0$ such that, for all $t\ge1$,

$$
\Gamma_0y_t=\Gamma_1y_{t-1}+\Psi z_t+\Pi\eta_t .
$$

$\Gamma_0$ may be singular; the pencil is assumed *regular*, i.e. $\det(\lambda\Gamma_0-\Gamma_1)$ is not identically zero in $\lambda$. Its generalized eigenvalues are the roots of $\det(\lambda\Gamma_0-\Gamma_1)=0$, with $\infty$ counted with algebraic multiplicity $n-\deg_\lambda\det(\lambda\Gamma_0-\Gamma_1)$; an eigenvalue is *unstable* if $|\lambda|>1$ (including $\infty$). A solution is *stable* if $\sup_{t}\mathbb{E}\|y_t\|^2<\infty$ whenever $\sup_t\mathbb{E}\|z_t\|^2<\infty$.

**From expectations to expectational errors.** Consider a system $A\,\mathbb{E}_tx_{t+1}=Bx_t+Cz_t$ with square matrices $A,B$, a regular pencil $\lambda A-B$ and $x_t=(X_t,x^J_t)$, where $x^J$ is the jump block and the other block is predetermined: $X_{t+1}$ is known at date $t$. Put $h_t=\mathbb{E}_tx^J_{t+1}$ and $\eta_t=x^J_t-h_{t-1}$, and let $A_J$ consist of the columns of $A$ that belong to $x^J$. Then

$$
Ax_t=Bx_{t-1}+Cz_{t-1}+A_J\eta_t,\qquad x^J_t=h_{t-1}+\eta_t .
$$

This is the canonical form for $y_t=(x_t,h_t)$ with the exogenous input $z_{t-1}$ at date $t$; its pencil is regular too, because its determinant is that of $\lambda A-B$ up to sign. The condition that $X_{t+1}$ is known at $t$ stays part of the system. The definition does not ask that the exogenous input be a martingale difference; where a theorem assumes this, it has to be checked for the shifted input.

## Depends on

- [Linear rational expectations difference system](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/linear-rational-expectations-system.md)

## Proof depends on

None.

## Sources

- Christopher A. Sims, Solving linear rational expectations models, Computational Economics 20(1-2), 1-20, 2002: [doi:10.1023/a:1020517101123](https://doi.org/10.1023/a:1020517101123)
- Thomas A. Lubik and Frank Schorfheide, Computing sunspot equilibria in linear rational expectations models, Journal of Economic Dynamics and Control 28(2), 273-285, 2003: [doi:10.1016/s0165-1889(02)00153-7](https://doi.org/10.1016/s0165-1889(02)00153-7)
