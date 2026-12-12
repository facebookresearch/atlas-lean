# Kirkwood-Buff Solution Theory

In a multicomponent fluid the integrals $G_{ij}$ of the pair correlation functions determine all composition derivatives of the chemical potentials, and through them the compressibility and the partial molar volumes.

Consider an $m$-component classical fluid in the grand canonical ensemble at inverse temperature $\beta>0$ and chemical potentials $\mu=(\mu_1,\dots,\mu_m)$ in an open set $D\subseteq\mathbb{R}^m$. Assume the thermodynamic limit gives a pressure $p(\beta,\mu)$ that is $C^2$ in $\mu$ on $D$, with densities $\rho_i=\partial p/\partial\mu_i>0$, and a translation-invariant limit state with pair correlation functions $g_{ij}=g_{ji}$ such that $h_{ij}=g_{ij}-1\in L^1(\mathbb{R}^3)$ and

$$
\lim\frac{1}{V}\bigl(\langle N_iN_j\rangle-\langle N_i\rangle\langle N_j\rangle\bigr)=B_{ij}:=\rho_i\delta_{ij}+\rho_i\rho_jG_{ij},\qquad G_{ij}=\int_{\mathbb{R}^3}h_{ij}(\mathbf r)\,d\mathbf r ,
$$

where the limit equals $\beta^{-1}\partial^2p/\partial\mu_i\partial\mu_j$. Assume the matrix $B=(B_{ij})$ is positive definite.

**Theorem.** (i) $\partial\rho_i/\partial(\beta\mu_j)=B_{ij}$, and the map $\mu\mapsto\rho$ is a local $C^1$ diffeomorphism with

$$
\frac{\partial(\beta\mu_i)}{\partial\rho_j}=(B^{-1})_{ij}\qquad(\text{at fixed }\beta\text{ and }\rho_k,\ k\ne j).
$$

(ii) Put $\boldsymbol\rho=(\rho_1,\dots,\rho_m)$ and $\mathbf a=B^{-1}\boldsymbol\rho$. The isothermal compressibility and partial molar volumes are

$$
\beta\,\kappa_T^{-1}=\boldsymbol\rho\cdot B^{-1}\boldsymbol\rho,\qquad \bar v_i=\frac{a_i}{\boldsymbol\rho\cdot\mathbf a}\quad(i=1,\dots,m),
$$

so that $\sum_i\rho_i\bar v_i=1$; for $m=1$ this reduces to $\rho\,\kappa_T/\beta=1+\rho G$.

## Context

Kirkwood-Buff theory is the exact bridge between molecular structure and solution thermodynamics, used to interpret preferential solvation, cosolvent effects and activity coefficients from scattering data and simulations. It requires no assumption of pairwise additivity of forces.

## Depends on

None.

## Proof depends on

None.

## Expansion

In finite volume, differentiating $\ln\Xi$ twice in $\beta\mu$ gives the covariance of particle numbers, and integrating the two-body densities shows that this covariance equals $\langle N_i\rangle\delta_{ij}$ plus the integrated truncated pair density; the hypothesis passes this to the limit, proving $\partial\rho_i/\partial(\beta\mu_j)=B_{ij}$. Positive definiteness and the inverse function theorem give (i). For (ii), a uniform dilation $\rho\mapsto s\rho$ at fixed composition gives $d(\beta\mu_i)=\sum_j(B^{-1})_{ij}\rho_j\,ds/s$, and the Gibbs-Duhem relation $dp=\sum_i\rho_i\,d\mu_i$ yields $\kappa_T$; the Maxwell relation $\bar v_i=(\partial\mu_i/\partial p)_{\beta,N}$ yields $\bar v_i$. Prerequisites include the finite-volume fluctuation identity, the inverse function theorem, and the exchange of thermodynamic limit and differentiation encoded in the hypothesis.

## Sources

- [J. G. Kirkwood and F. P. Buff, The statistical mechanical theory of solutions. I, J. Chem. Phys. 19 (1951) 774-777](https://doi.org/10.1063/1.1748352)
