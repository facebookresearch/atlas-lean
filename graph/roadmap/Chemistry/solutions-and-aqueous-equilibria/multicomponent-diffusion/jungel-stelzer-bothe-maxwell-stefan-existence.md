# Jüngel–Stelzer and Bothe global existence and entropy dissipation theorem for Maxwell–Stefan diffusion

The Maxwell–Stefan equations for an ideal multicomponent mixture with no-flux boundary conditions have global bounded weak solutions that dissipate the mixing entropy and converge exponentially to the homogeneous composition with the same species masses.

Let $n\ge2$, let $\Omega\subset\mathbb{R}^d$, $d\in\{1,2,3\}$, be a bounded domain with Lipschitz boundary and outer normal $\nu$, and let $D_{ij}=D_{ji}>0$ ($i\ne j$) be the Maxwell–Stefan diffusivities. For mole fractions $c=(c_1,\dots,c_n)$ of an isothermal, isobaric ideal mixture, the Maxwell–Stefan system is

$$\partial_tc_i+\operatorname{div}J_i=0,\qquad\nabla c_i=-\sum_{j\ne i}\frac{c_jJ_i-c_iJ_j}{D_{ij}}\qquad(i=1,\dots,n)\ \text{ in }\Omega\times(0,\infty),$$

subject to $\sum_{i=1}^nJ_i=0$, $\sum_{i=1}^nc_i=1$, the no-flux condition $J_i\cdot\nu=0$ on $\partial\Omega$, and initial data $c_i(\cdot,0)=c_i^0$ measurable with $c_i^0\ge0$ and $\sum_ic_i^0=1$ a.e. The flux–force relations are not explicit: on $\{c\in(0,1)^n:\sum c_i=1\}$ the linear map $J\mapsto(-\sum_{j\ne i}(c_jJ_i-c_iJ_j)/D_{ij})_i$ is invertible on $\{\sum_iJ_i=0\}$ onto $\{\sum_i\nabla c_i=0\}$, and the system is a cross-diffusion system for $n-1$ independent unknowns.

*Theorem.* (1) There exists a global weak solution with $0\le c_i\le1$, $\sum_ic_i=1$ a.e., $\sqrt{c_i}\in L^2_{\mathrm{loc}}([0,\infty);H^1(\Omega))$, and $\int_\Omega c_i(t)\,dx=\int_\Omega c_i^0\,dx$ for all $t$. (2) With the entropy $H(c)=\int_\Omega\sum_ic_i(\ln c_i-1)\,dx$, there is $\kappa>0$ depending only on the $D_{ij}$ such that

$$H(c(t))+\kappa\sum_{i=1}^n\int_0^t\!\!\int_\Omega|\nabla\sqrt{c_i}|^2\,dx\,ds\le H(c^0)\qquad\text{for all }t\ge0 .$$

(3) With $\bar c_i=|\Omega|^{-1}\int_\Omega c_i^0\,dx$, there are $C,\lambda>0$ with $\sum_i\|c_i(t)-\bar c_i\|_{L^1(\Omega)}\le Ce^{-\lambda t}$ for all $t\ge0$. Species with zero initial mass vanish identically, and the remaining ones form a Maxwell–Stefan system of the same type.

## Context

Graduate transport phenomena and nonlinear PDE. Maxwell–Stefan diffusion governs gas mixtures in which the flux of each species depends on all composition gradients, and Fick's law with a single diffusivity is false; uphill diffusion is possible. Bothe proved local-in-time well-posedness of strong solutions; the entropy structure is what gives global existence.

## Depends on

None.

## Proof depends on

None.

## Expansion

Eliminate $c_n=1-\sum_{i<n}c_i$ and $J_n=-\sum_{i<n}J_i$ to write $J'=-A(c')^{-1}\nabla c'$ for an $(n-1)\times(n-1)$ matrix $A(c')$. In entropy variables $w_i=\ln(c_i/c_n)$ the system becomes $\partial_tc'(w)=\operatorname{div}(B(w)\nabla w)$ with $B$ symmetric positive definite, and the inverse map $w\mapsto c'(w)$ takes values in the open simplex, which gives the $L^\infty$ bounds without a maximum principle. Testing with $w$ gives the entropy inequality, using a lower bound of $B$ by a multiple of $\operatorname{diag}(c_i)$ derived from the Perron–Frobenius structure of the Maxwell–Stefan matrix. Existence follows by time discretization, regularization in $w$ and compactness (Aubin–Lions); exponential decay follows from the entropy inequality via the logarithmic Sobolev or Poincaré inequality on $\Omega$ and the Csiszár–Kullback inequality. Missing prerequisites: invertibility of the Maxwell–Stefan matrix on the zero-sum subspace, the boundedness-by-entropy transformation, and the Aubin–Lions compactness lemma.

## Sources

- A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for multicomponent mixtures*, SIAM Journal on Mathematical Analysis 45 (2013), no. 4, 2421–2440, doi:10.1137/120898164.
- D. Bothe, *On the Maxwell-Stefan approach to multicomponent diffusion*, Progress in Nonlinear Differential Equations and Their Applications (2011), 81–93, doi:10.1007/978-3-0348-0075-4_5.
