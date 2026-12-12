# Watson Isomorphic Rovibrational Hamiltonian

In Eckart axes and normal coordinates, the exact nonrelativistic rovibrational Hamiltonian of a nonlinear molecule equals Watson's compact form: a rotational term in the inverse effective inertia tensor, a normal-mode kinetic term, and a single mass-dependent pseudopotential.

Let a nonlinear molecule of $N$ nuclei have its center-of-mass motion removed and be described in the Eckart frame of [Eckart Conditions and Existence of the Eckart Frame](eckart-frame-conditions.md) by Euler angles and mass-weighted normal coordinates $Q_1, \dots, Q_{3N-6}$, defined by $\rho_i = a_i + m_i^{-1/2} \sum_k l_{i,k} Q_k$ with $l_{i,k} \in \mathbb{R}^3$ orthonormal in the sense $\sum_i l_{i,k} \cdot l_{i,l} = \delta_{kl}$. Define the Coriolis constants $\zeta^{\alpha}_{kl} = \sum_i \sum_{\beta\gamma} \varepsilon_{\alpha\beta\gamma} \, l_{i,k\beta} \, l_{i,l\gamma}$, the momenta $P_k = -i\hbar \, \partial/\partial Q_k$, and the vibrational angular momentum $\pi_\alpha = \sum_{kl} \zeta^\alpha_{kl} Q_k P_l$. Let $I_{\alpha\beta}(Q)$ be the instantaneous inertia tensor and

$$
I'_{\alpha\beta} = I_{\alpha\beta} - \sum_{k,l,m} \zeta^{\alpha}_{km} \zeta^{\beta}_{lm} Q_k Q_l , \qquad \mu = (I')^{-1},
$$

on the open set of configurations where $I'$ is positive definite. Let $J_\alpha$ be the molecule-fixed components of total angular momentum, satisfying $[J_\alpha, J_\beta] = -i\hbar \sum_\gamma \varepsilon_{\alpha\beta\gamma} J_\gamma$, and let $V(Q)$ be the potential. Then, acting on wavefunctions normalized with the volume element $\sin\theta \, d\theta \, d\phi \, d\chi \, dQ_1 \cdots dQ_{3N-6}$, the Darling-Dennison form of the kinetic operator equals

$$
H = \tfrac12 \sum_{\alpha\beta} (J_\alpha - \pi_\alpha)\, \mu_{\alpha\beta}\, (J_\beta - \pi_\beta) + \tfrac12 \sum_k P_k^2 - \frac{\hbar^2}{8} \sum_\alpha \mu_{\alpha\alpha} + V .
$$

All Jacobian factors $\det(\mu)^{\pm 1/4}$ of the Darling-Dennison operator cancel, leaving only the term $-(\hbar^2/8)\operatorname{tr}\mu$.

## Context

Watson's Hamiltonian is the standard starting point for vibration-rotation perturbation theory, contact transformations, and variational rovibrational computations. Its compactness exposes how centrifugal distortion and Coriolis coupling enter through $\mu$ and $\pi$.

## Depends on

- [Eckart Conditions and Existence of the Eckart Frame](eckart-frame-conditions.md)

## Proof depends on

- [Eckart Conditions and Existence of the Eckart Frame](eckart-frame-conditions.md)

## Expansion

Start from the Darling-Dennison operator $\tfrac12 \mu^{1/4} \sum (J_\alpha - \pi_\alpha)\mu_{\alpha\beta}\mu^{-1/2}(J_\beta - \pi_\beta)\mu^{1/4} + \tfrac12 \sum_k \mu^{1/4} P_k \mu^{-1/2} P_k \mu^{1/4} + V$, with $\mu = \det \mu_{\alpha\beta}$, obtained by the Podolsky transformation of the classical Eckart-frame kinetic energy. The key identities are that $J_\alpha$ commutes with every function of $Q$, that the commutators $[\pi_\alpha, \mu_{\alpha\beta}]$ combine with derivatives of $\det\mu$ through the explicit quadratic form of $I'$ and the orthogonality of the $l$-vectors, and that the second-derivative terms in $\mu^{\pm 1/4}$ collapse to the trace term. Prerequisites: the classical Eckart-frame kinetic energy and its inversion to $\mu$, the Podolsky quantization rule on a Riemannian manifold, anomalous commutation relations of molecule-fixed angular momentum, and the zeta-matrix identities of the $l$-vectors.

## Sources

- J. K. G. Watson, Simplification of the molecular vibration-rotation hamiltonian, Mol. Phys. 15, 479-490 (1968), [doi:10.1080/00268976800101381](https://doi.org/10.1080/00268976800101381)
