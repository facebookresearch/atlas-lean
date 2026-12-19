# Tix Strict Positivity of the Brown-Ravenhall Operator

Up to and including the critical coupling, the one-electron Brown-Ravenhall operator is bounded below by a fixed strictly positive fraction of the electron rest energy, so the no-pair Hamiltonian has no spectrum near zero or below.

Use the notation of [Brown-Ravenhall Operator Critical Coupling](brown-ravenhall-critical-charge.md): units $\hbar=m=c=1$, $D_0=-i\boldsymbol{\alpha}\cdot\nabla+\beta$, $\Lambda_+=\mathbf{1}_{(0,\infty)}(D_0)$, the form

$$
b_\gamma[\psi]=\langle\psi,D_0\psi\rangle-\gamma\Big\langle\psi,\frac{1}{|x|}\psi\Big\rangle,\qquad \psi\in\Lambda_+H^{1/2}(\mathbb{R}^3;\mathbb{C}^4),
$$

and $\gamma_c=2/(\pi/2+2/\pi)$. Let $B_\gamma$ denote the self-adjoint operator on $\Lambda_+L^2(\mathbb{R}^3;\mathbb{C}^4)$ associated with the closure of $b_\gamma$ for $0\le\gamma\le\gamma_c$.

**Theorem.** There is an explicit constant $\beta_0\in(0,1)$, independent of $\gamma$, such that for all $0\le\gamma\le\gamma_c$ and all $\psi\in\Lambda_+H^{1/2}(\mathbb{R}^3;\mathbb{C}^4)$,

$$
b_\gamma[\psi]\ge(1-\beta_0)\,\|\psi\|^2 .
$$

In particular $\inf\sigma(B_\gamma)\ge 1-\beta_0>0$, that is, at least $(1-\beta_0)mc^2$ in physical units.

## Context

Boundedness from below at critical coupling still allows the spectrum to reach zero or negative values, which would make the no-pair energy unphysical. Strict positivity shows that, even at the largest admissible nuclear charge, the relativistic one-electron atom in the no-pair picture keeps a positive ground-state energy.

## Depends on

- [Brown-Ravenhall Operator Critical Coupling](brown-ravenhall-critical-charge.md)

## Proof depends on

- [Brown-Ravenhall Operator Critical Coupling](brown-ravenhall-critical-charge.md)

## Expansion

One decomposes $\Lambda_+H^{1/2}$ into partial waves and writes $b_\gamma$ in momentum space, where the kinetic term is multiplication by $\sqrt{p^2+1}$ and the Coulomb term is an integral operator. The massless critical inequality gives control of the Coulomb term by $|p|$, and a refined trial-function (Schur test) estimate, with weights adapted to the mass $1$, bounds the Coulomb part by $\gamma$ times a quantity strictly smaller than $\sqrt{p^2+1}$ by a uniform multiple of the rest mass. Optimizing the weights channel by channel gives an explicit $\beta_0<1$ valid for all $\gamma\le\gamma_c$. Prerequisites are the Schur test for positive integral kernels, the partial-wave form of the Brown-Ravenhall operator, and explicit bounds on the Legendre-function kernels arising in each channel.

## Sources

- [C. Tix, Strict positivity of a relativistic Hamiltonian due to Brown and Ravenhall, Bull. London Math. Soc. 30 (1998) 283-290](https://doi.org/10.1112/S0024609397004256)
