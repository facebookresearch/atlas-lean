# Shear power from frequency-dependent diffusion

On the cylinder $\mathbb R_x\times(\mathbb R/2\pi\mathbb Z)_y$, let $v$ be smooth, real and of angular mean zero. With known $\kappa>0$ and forcing frequency $\Omega\ge0$, consider the linear equation

$$
 u_t+v(y)\cos(\Omega t)u_x=\kappa(u_{xx}+u_{yy}).
$$

Start from a product probability: uniform in $y$, with any longitudinal law of finite variance $V_0$. Write $V(t)$ for the variance of $x$ under $u_t$. Here a weak probability solution is a family $(u_t)_{t\ge0}$ of Borel probability measures on the cylinder, with $u_0$ the initial law, such that $\int\phi\,du_t-\int\phi\,du_0=\int_0^t\int\big(\kappa(\phi_{xx}+\phi_{yy})+v(y)\cos(\Omega s)\phi_x\big)\,du_s\,ds$ for every $t\ge0$ and every smooth $\phi$ on the cylinder with compact support in $x$; it is narrowly continuous when $t\mapsto\int\psi\,du_t$ is continuous for every bounded continuous $\psi$. The claims hold for every narrowly continuous weak probability solution with second longitudinal moment bounded on compact time intervals, and such solutions exist. Write $v_n=(2\pi)^{-1}\int_0^{2\pi}v(y)e^{-iny}\,dy$, $a_n=\kappa n^2$, and $S_n=|v_n|^2+|v_{-n}|^2$ for $n\ge1$. Then for $\Omega>0$ the effective diffusivity $D(\Omega)=\lim_{t\to\infty}(V(t)-V_0)/(2t)$ satisfies

$$
 D(\Omega)=\kappa+\frac12\sum_{n\ge1}S_n\frac{a_n}{a_n^2+\Omega^2},\qquad
 |V(t)-V_0-2tD(\Omega)|\le\sum_{n\ge1}\frac{S_n}{a_n^2+\Omega^2}\left(\frac{a_n}{2\Omega}+3\right).
$$

The remainder bound is uniform in $t\ge0$ at fixed positive frequency. Steady forcing ($\Omega=0$) has $D(0)=\lim_{t\to\infty}(V(t)-V_0)/(2t)=\kappa+\sum_{n\ge1}S_n/a_n$: its enhancement above $\kappa$ is twice the limit of the enhancements at positive frequencies tending to zero. Thus $D(0)\ne\lim_{\Omega\downarrow0}D(\Omega)$ whenever $v\not\equiv0$.

Exact values of $D$ at any sequence of distinct positive frequencies tending to zero determine **every** $S_n$. Conversely the full response, including its steady value, depends only on these powers, so it cannot recover the phases: two shears with the same powers $S_n$ have the same response. This uniqueness statement does not claim stable inversion of noisy data.

## Depends on

- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Identity theorem for agreement on a sequence](../../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md)

## Expansion

A good expansion links:

- A page stating that a weak probability solution in the stated class exists, given by the law of the diffusion with drift $(v(y)\cos(\Omega t),0)$ and diffusion matrix $\sqrt{2\kappa}\,I_2$ started from the product law.
- A page stating that the weak identity extends to test functions $p(x)e(y)$ with $p$ a polynomial of degree at most two, for solutions whose second longitudinal moment is bounded on compact time intervals.
- A page stating that, for such solutions, the transverse marginal stays uniform and the longitudinal mean stays constant; [Fejér's theorem](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fejer.md) gives the density of trigonometric polynomials this uses.
- A page stating that the mixed moments $\int(x-\bar x)e^{-iny}\,du_t$ equal $v_n\int_0^te^{-a_{|n|}(t-s)}\cos(\Omega s)\,ds$.
- A page stating the variance identity $V(t)-V_0-2\kappa t=2\sum_{n\ge1}S_n\int_0^t\cos(\Omega s)\int_0^se^{-a_n(s-r)}\cos(\Omega r)\,dr\,ds$.
- A page stating that the Fourier coefficients of a smooth function on the circle satisfy $|v_n|\le\|v''\|_\infty/n^2$.
- A page stating that $z\mapsto\sum_{n\ge1}S_na_n/(a_n^2+z)$ is holomorphic off the points $-a_n^2$, with residue $S_ja_j$ at $-a_j^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.4) and (6.1.6), printed pp. 209–210, for the heat equation and its separated modes, and §6.1.3(c), printed p. 212, for periodic boundary conditions. The main result is derived here.
