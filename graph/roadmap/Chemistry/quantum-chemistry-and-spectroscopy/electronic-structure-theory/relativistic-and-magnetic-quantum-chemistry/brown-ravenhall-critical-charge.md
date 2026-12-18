# Brown-Ravenhall Operator Critical Coupling

The one-electron Brown-Ravenhall operator, the Coulomb-Dirac operator compressed to free positive-energy states, is bounded below if and only if the coupling satisfies $\gamma\le\gamma_c=2/(\pi/2+2/\pi)\approx 0.906$.

Use units $\hbar=m=c=1$. Let $D_0=-i\boldsymbol{\alpha}\cdot\nabla+\beta$ on $L^2(\mathbb{R}^3;\mathbb{C}^4)$, so that $D_0^2=1-\Delta$, and let $\Lambda_+=\mathbf{1}_{(0,\infty)}(D_0)$ be the projector onto its positive spectral subspace. For a coupling constant $\gamma\ge 0$ (physically $\gamma=Z\alpha$) define the quadratic form

$$
b_\gamma[\psi]=\langle\psi,D_0\psi\rangle-\gamma\Big\langle\psi,\frac{1}{|x|}\psi\Big\rangle,\qquad \psi\in\Lambda_+H^{1/2}(\mathbb{R}^3;\mathbb{C}^4),
$$

on the Hilbert space $\Lambda_+L^2(\mathbb{R}^3;\mathbb{C}^4)$; formally $b_\gamma$ is the form of $\Lambda_+(D_0-\gamma|x|^{-1})\Lambda_+$. Set

$$
\gamma_c=\frac{2}{\frac{\pi}{2}+\frac{2}{\pi}} .
$$

**Theorem.** The form $b_\gamma$ is bounded below on $\Lambda_+H^{1/2}$, that is, $\inf\{b_\gamma[\psi]:\psi\in\Lambda_+H^{1/2},\ \|\psi\|=1\}>-\infty$, if and only if $0\le\gamma\le\gamma_c$. For $\gamma>\gamma_c$ this infimum is $-\infty$.

## Context

The Brown-Ravenhall operator is the one-particle building block of the no-pair Hamiltonians used in relativistic quantum chemistry. The critical value $\gamma_c\approx 0.906$ corresponds to nuclear charge about $124$, larger than the Chandrasekhar-operator threshold $2/\pi$ given by Kato's inequality but smaller than the Dirac-Coulomb threshold $1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Both the kinetic and Coulomb parts commute with rotations and with dilations up to the mass term, so the critical constant is determined by the massless operator, for which $b_\gamma$ is homogeneous of degree $-1$. Decomposing positive-energy spinors into partial waves and passing to Fourier space, the massless form becomes a family of integral operators on the half-line whose sharp constants are found by Mellin transform; the lowest angular momentum channel gives exactly $\gamma_c$. The mass term is a bounded positive perturbation, so boundedness from below holds iff the massless form is nonnegative, and scaling a trial state in the critical channel shows unboundedness above $\gamma_c$. Prerequisites are the partial-wave decomposition of $\Lambda_+$, Mellin diagonalization of homogeneous kernels with explicit Legendre-function integrals, and Fourier-space Hardy inequalities.

## Sources

- [W. D. Evans, P. Perry and H. Siedentop, The spectrum of relativistic one-electron atoms according to Bethe and Salpeter, Commun. Math. Phys. 178 (1996) 733-746](https://doi.org/10.1007/BF02108822)
