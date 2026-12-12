# Reversibility and Symplecticity of the RESPA Multiple-Time-Step Integrator

The reversible reference system propagator (impulse multiple-time-step method) is a palindromic composition of exact flows of kinetic, fast and slow potential energies, and is therefore symplectic, symmetric, time-reversible and second-order accurate.

Let $M$ be symmetric positive definite, $T(p)=\tfrac12p^{\mathsf T}M^{-1}p$, and $V_{\rm f},V_{\rm s}:\mathbb{R}^d\to\mathbb{R}$ smooth fast and slow potentials, $H=T+V_{\rm f}+V_{\rm s}$. Write the exact flows of the separate parts as the kick $\kappa^{V}_t(q,p)=(q,p-t\nabla V(q))$ and the drift $\delta_t(q,p)=(q+tM^{-1}p,p)$. For an outer step $h$ and an integer $n\ge 1$, put $\theta=h/n$ and

$$
\Psi_h=\kappa^{V_{\rm s}}_{h/2}\circ\bigl(\kappa^{V_{\rm f}}_{\theta/2}\circ\delta_{\theta}\circ\kappa^{V_{\rm f}}_{\theta/2}\bigr)^{n}\circ\kappa^{V_{\rm s}}_{h/2}.
$$

In Liouville-operator notation this is the symmetric Trotter factorization $e^{iLh}\approx e^{iL_{\rm s}h/2}\bigl(e^{iL_{\rm f}\theta/2}e^{iL_T\theta}e^{iL_{\rm f}\theta/2}\bigr)^{n}e^{iL_{\rm s}h/2}$, with the operator ordering reversed relative to map composition.

Theorem. For every $h\in\mathbb{R}$ and every $n\ge 1$, $\Psi_h$ is a smooth diffeomorphism of $\mathbb{R}^{2d}$ with: (i) $\Psi_h^*\bigl(\sum_i dq_i\wedge dp_i\bigr)=\sum_i dq_i\wedge dp_i$; (ii) $\Psi_{-h}=\Psi_h^{-1}$; (iii) $\rho\circ\Psi_h\circ\rho=\Psi_h^{-1}$ for $\rho(q,p)=(q,-p)$. For fixed $n$, $\Psi_h(y)-\varphi^H_h(y)=O(h^3)$ locally uniformly in $y$, where $\varphi^H_t$ is the exact flow of $H$.

## Context

RESPA lets molecular dynamics codes evaluate expensive slow forces (long-range electrostatics) once per outer step while resolving fast bonded forces with an inner step. Its geometric properties underpin its good long-time energy behaviour away from resonant step sizes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Each factor is the exact time-$t$ flow of the Hamiltonian $V_{\rm s}$, $V_{\rm f}$ or $T$, hence symplectic, and compositions of symplectic maps are symplectic. Each factor satisfies $\phi_{-t}=\phi_t^{-1}$ and $\rho\circ\phi_t\circ\rho=\phi_{-t}$ because the potential terms do not depend on $p$ and $T$ is even in $p$; reversing a palindromic composition then gives (ii) and (iii). Second order follows because the composition is symmetric and consistent (each Hamiltonian's step fractions sum to $h$), and symmetric consistent methods have even order. Needed prerequisites are the exact solution formulas for kicks and drifts, closure of symplectic and reversible maps under palindromic composition, and the even-order lemma for symmetric one-step methods.

## Sources

- M. Tuckerman, B. J. Berne, G. J. Martyna, Reversible multiple time scale molecular dynamics, J. Chem. Phys. 97 (1992) 1990-2001. [doi:10.1063/1.463137](https://doi.org/10.1063/1.463137)
