# Degenerate first-order Rayleigh–Schrödinger perturbation theory

For a Hermitian family $H(\lambda) = H_0 + \lambda V$ on a finite-dimensional Hilbert space and a $g$-fold degenerate eigenspace $\mathcal{E}_0$ of $H_0$ with orthogonal projection $P_0$, the first-order energy shifts are the eigenvalues of the secular operator $P_0 V P_0|_{\mathcal{E}_0}$.

**Theorem.** Let $\mathcal{H}$ be a finite-dimensional complex inner-product space, let $H_0, V : \mathcal{H} \to \mathcal{H}$ be Hermitian linear operators, and set $H(\lambda) = H_0 + \lambda V$ for $\lambda \in \mathbb{R}$. Let $E_0 \in \mathbb{R}$ be an eigenvalue of $H_0$ with $g$-dimensional eigenspace $\mathcal{E}_0 = \ker(H_0 - E_0 I)$ ($g \ge 1$) and orthogonal projection $P_0 : \mathcal{H} \to \mathcal{E}_0$.

**1. Secular equation.** Let $W = P_0 V P_0|_{\mathcal{E}_0} : \mathcal{E}_0 \to \mathcal{E}_0$ be the compressed Hermitian perturbation operator, with real eigenvalues $E_1^{(1)} \le \dots \le E_g^{(1)}$ (counting multiplicity). Then there exist real-analytic eigenvalue branches $\lambda \mapsto E_\alpha(\lambda)$ and orthonormal eigenvector branches $\lambda \mapsto |\psi_\alpha(\lambda)\rangle$ ($\alpha = 1, \dots, g$) of $H(\lambda)$ near $\lambda = 0$ satisfying

$$
E_\alpha(\lambda) = E_0 + \lambda E_\alpha^{(1)} + O(\lambda^2), \qquad P_0 V |\psi_\alpha(0)\rangle = E_\alpha^{(1)} |\psi_\alpha(0)\rangle,
$$

where $|\psi_\alpha(0)\rangle \in \mathcal{E}_0$ form an orthonormal eigenbasis of $W$ (the **good zeroth-order basis**).

**2. Lifting of degeneracy.** If an eigenvalue $E_\alpha^{(1)}$ of $W$ is simple, its zeroth-order eigenstate $|\psi_\alpha(0)\rangle$ is unique up to a phase and its energy branch separates linearly from all other branches for small $\lambda \ne 0$. In any orthonormal basis $\{|\phi_a\rangle\}_{a=1}^g$ of $\mathcal{E}_0$, the first-order shifts are the roots of $\det(\langle\phi_a|V|\phi_b\rangle - E^{(1)}\delta_{ab}) = 0$.

## Context

Essential finite-dimensional spectral tool for atomic Zeeman and linear Stark splittings, complementing non-degenerate perturbation formulas when unperturbed atomic shells have symmetry degeneracy.

## Depends on

- [First-order energy correction](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/pert-e1.md)

## Proof depends on

- [First-order energy correction](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/pert-e1.md)

## Expansion

By Rellich's theorem for Hermitian matrix families $H(\lambda) = H_0 + \lambda V$, the eigenvalues and orthonormal eigenvectors are real-analytic in $\lambda$ near $0$. Expanding the perturbed eigenvalue equation $H(\lambda)|\psi(\lambda)\rangle = E(\lambda)|\psi(\lambda)\rangle$ in powers of $\lambda$ gives $|\psi^{(0)}\rangle \in \mathcal{E}_0$ at order $\lambda^0$, and projecting the order-$\lambda^1$ equation $(H_0 - E_0)|\psi^{(1)}\rangle + (V - E^{(1)})|\psi^{(0)}\rangle = 0$ with $P_0$ annihilates $(H_0 - E_0)|\psi^{(1)}\rangle$ (since $P_0(H_0 - E_0) = 0$) and leaves $P_0 V|\psi^{(0)}\rangle = E^{(1)}|\psi^{(0)}\rangle$.

## Sources

- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed. (Springer, 1976), Chapter II, Sections 6.1–6.2, [doi.org](https://doi.org/10.1007/978-3-642-66282-9).
- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Section 5.2, [doi.org](https://doi.org/10.1017/9781108587280).
