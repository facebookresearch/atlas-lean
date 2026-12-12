# MCTDH Variational Equations and Quasi-Optimality Theorem

The multiconfiguration time-dependent Hartree equations follow from the Dirac-Frenkel principle on the Tucker-format manifold; they conserve norm and energy and orthonormality, and, while the single-particle density matrices stay well conditioned, the error is bounded by a multiple of the best-approximation error.

**Ansatz.** Let $f\ge2$, let $\mathcal{H}_k=L^2(\Omega_k)$ for domains $\Omega_k\subset\mathbb{R}^{d_k}$, and $\mathcal{H}=\bigotimes_{k=1}^f\mathcal{H}_k$. Fix ranks $n_k\ge1$ and multi-indices $J=(j_1,\dots,j_f)$ with $1\le j_k\le n_k$. The MCTDH manifold $\mathcal{M}$ consists of

$$
u(x_1,\dots,x_f)=\sum_{J}a_J\prod_{k=1}^f\varphi^{(k)}_{j_k}(x_k),
$$

with coefficient tensor $a=(a_J)$ and orthonormal single-particle functions $\varphi^{(k)}_1,\dots,\varphi^{(k)}_{n_k}\in\mathcal{H}_k$, such that every single-particle density matrix $\rho^{(k)}\in\mathbb{C}^{n_k\times n_k}$, $\rho^{(k)}_{jl}=\sum_{J:\,j_k=j}\sum_{L:\,l_k=l,\ L_i=J_i\ (i\neq k)}\overline{a_J}\,a_L$, is invertible.

**Statement.** Let $H=T+V$ be self-adjoint on $\mathcal{H}$, where $T=\sum_kT_k$ with $T_k$ self-adjoint on $\mathcal{H}_k$ and $V$ is bounded. Applying the Dirac-Frenkel principle on $\mathcal{M}$ with the gauge $\langle\varphi^{(k)}_j,\partial_t\varphi^{(k)}_l\rangle=0$ yields the MCTDH equations

$$
i\hbar\,\dot a_J=\sum_L\langle\Phi_J,H\Phi_L\rangle a_L,\qquad i\hbar\,\partial_t\varphi^{(k)}=\bigl(I-P^{(k)}\bigr)\bigl(\rho^{(k)}\bigr)^{-1}\langle H\rangle^{(k)}\varphi^{(k)},
$$

where $\Phi_J=\prod_k\varphi^{(k)}_{j_k}$, $\varphi^{(k)}$ is the column of single-particle functions, $P^{(k)}$ is the orthogonal projection onto their span and $\langle H\rangle^{(k)}$ is the mean-field operator matrix. Solutions preserve the orthonormality of the single-particle functions and conserve $\|u\|$ and $\langle u,Hu\rangle$. Moreover, let $\psi$ be the exact solution on $[0,\bar t]$ and assume: there is a best approximation $v(t)\in\mathcal{M}$ with $\|\psi(t)-v(t)\|\le\delta$ and $\|\dot\psi(t)-\dot v(t)\|$ bounded, $v$ is a $C^1$ curve in $\mathcal{M}$, the density matrices of $v(t)$ and of the MCTDH solution $u(t)$ satisfy $\|(\rho^{(k)})^{-1}\|\le\kappa$, and $u(0)=v(0)$. Then there are $\delta_0>0$ and $C<\infty$, depending only on $\bar t$, $\hbar$, $\kappa$, $\|V\|$ and these bounds, such that $\delta\le\delta_0$ implies

$$
\|u(t)-\psi(t)\|\le C\,\delta,\qquad 0\le t\le\bar t .
$$

## Context

MCTDH is the workhorse method for high-dimensional quantum dynamics of molecules, including photodissociation, vibronic spectra through conical intersections and reactive scattering, and its quasi-optimality explains why compact Tucker-format wavefunctions remain accurate.

## Depends on

- [Dirac-Frenkel Time-Dependent Variational Principle Theorem](dirac-frenkel-variational-principle.md)

## Proof depends on

- [Dirac-Frenkel Time-Dependent Variational Principle Theorem](dirac-frenkel-variational-principle.md)

## Expansion

The MCTDH manifold has complex-linear tangent spaces and contains the rays through its points, so the Dirac-Frenkel theorem yields conservation of norm and energy; the gauge condition fixes the non-uniqueness of the parametrization and makes the tangent-space projection explicit as a sum over factors, which gives the coefficient and single-particle equations. Conte and Lubich bound the curvature of $\mathcal{M}$ in terms of $\kappa$ and the coefficient norm, show that the tangent projection $P(u)$ is Lipschitz in $u$ with constant proportional to $\kappa/\|u\|$, and handle the unbounded kinetic part through the splitting $H=T+V$, since $T$ maps tangent vectors into the tangent space up to the factor structure. A Gronwall argument on $u-v$ then gives quasi-optimality while the density matrices stay well conditioned. Prerequisites include Tucker tensor manifolds, their tangent spaces and curvature bounds, single-particle density matrices, and Gronwall estimates.

## Sources

- [H.-D. Meyer, U. Manthe, L. S. Cederbaum, The multi-configurational time-dependent Hartree approach, Chem. Phys. Lett. 165, 73-78 (1990)](https://doi.org/10.1016/0009-2614%2890%2987014-I)
- [D. Conte, C. Lubich, An error analysis of the multi-configuration time-dependent Hartree method of quantum dynamics, ESAIM: M2AN 44, 759-780 (2010)](https://doi.org/10.1051/m2an/2010018)
