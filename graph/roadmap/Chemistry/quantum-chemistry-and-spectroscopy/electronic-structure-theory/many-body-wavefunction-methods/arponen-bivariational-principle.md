# Arponen Bivariational Principle

With independent bra and ket, the energy quotient is stationary exactly at pairs of left and right eigenvectors, and its exponential parametrizations give the coupled-cluster amplitude and Lambda equations as stationarity conditions.

Let $\mathcal{H}$ be a finite-dimensional complex vector space with dual $\mathcal{H}^*$, write $\langle \tilde{\Psi} | \Psi \rangle$ for the pairing of $\tilde{\Psi} \in \mathcal{H}^*$ with $\Psi \in \mathcal{H}$, and let $H$ be a linear operator on $\mathcal{H}$, not necessarily Hermitian. On the open set $\mathcal{U} = \{ (\tilde{\Psi}, \Psi) \in \mathcal{H}^* \times \mathcal{H} : \langle \tilde{\Psi} | \Psi \rangle \neq 0 \}$ define the holomorphic bivariational functional

$$
\mathcal{E}(\tilde{\Psi}, \Psi) = \frac{\langle \tilde{\Psi} | H | \Psi \rangle}{\langle \tilde{\Psi} | \Psi \rangle} .
$$

**Theorem (bivariational principle).** A point $(\tilde{\Psi}, \Psi) \in \mathcal{U}$ is a stationary point of $\mathcal{E}$ if and only if there is $E \in \mathbb{C}$ with $H\Psi = E\Psi$ and $\tilde{\Psi} H = E \tilde{\Psi}$; in that case $\mathcal{E}(\tilde{\Psi}, \Psi) = E$.

**Theorem (coupled-cluster Lagrangian).** Let $\mathcal{H}$ be the $N$-electron space of a finite spin-orbital basis with reference determinant $\Phi_0$, excitation operators $X_\mu$, cluster operators $T = \sum_\mu t_\mu X_\mu$ and de-excitation operators $\Lambda = \sum_\mu \lambda_\mu X_\mu^\dagger$ over all excitations, with $t, \lambda \in \mathbb{C}^m$. The map $(t, \lambda) \mapsto (\langle \Phi_0 | (1 + \Lambda) e^{-T}, \, e^{T}\Phi_0)$ is a bijection onto $\mathcal{M} = \{ (\tilde{\Psi}, \Psi) : \langle \Phi_0 | \Psi \rangle = 1, \ \langle \tilde{\Psi} | \Psi \rangle = 1 \}$, and $\mathcal{E}$ restricted to $\mathcal{M}$ equals

$$
\mathcal{L}(t, \lambda) = \langle \Phi_0 | (1 + \Lambda) e^{-T} H e^{T} | \Phi_0 \rangle .
$$

The point $(t, \lambda)$ is stationary for $\mathcal{L}$ if and only if $e^{T}\Phi_0$ and $\langle \Phi_0 | (1+\Lambda) e^{-T}$ are right and left eigenvectors of $H$ for a common eigenvalue $E = \mathcal{L}(t, \lambda)$. Stationarity in $\lambda_\mu$ is the amplitude equation $\langle \Phi_0 | X_\mu^\dagger e^{-T} H e^{T} | \Phi_0 \rangle = 0$, and stationarity in $t_\mu$ is the Lambda equation. The same holds for Arponen's extended parametrization $\langle \tilde{\Psi} | = \langle \Phi_0 | e^{S^\dagger} e^{-T}$ with $S$ a cluster operator.

## Context

The bivariational principle replaces the Rayleigh-Ritz principle when the trial bra and ket are parametrized differently, as in coupled cluster. It turns the CC energy into a stationary functional, which gives the 2n+1 rule for CC response and analytic gradients, and Laestadius and Kvaal use it for a rigorous local analysis of extended coupled cluster.

## Depends on

- [Exponential Parametrization Theorem of Coupled Cluster](coupled-cluster-exponential-bijection.md)

## Proof depends on

- [Exponential Parametrization Theorem of Coupled Cluster](coupled-cluster-exponential-bijection.md)

## Expansion

The derivative of $\mathcal{E}$ in the bra direction $\delta$ is $\langle \delta | (H - \mathcal{E}) | \Psi \rangle / \langle \tilde{\Psi} | \Psi \rangle$, which vanishes for all $\delta$ exactly when $H\Psi = \mathcal{E}\Psi$, and symmetrically in the ket. For the Lagrangian, the exponential parametrization theorem gives the ket bijection onto $\langle \Phi_0 | \Psi \rangle = 1$, its adjoint version gives the bra bijection onto functionals with value $1$ on $\Phi_0$, and multiplication by the invertible $e^{-T}$ moves this onto $\langle \tilde{\Psi} | \Psi \rangle = 1$. Because $\mathcal{E}$ is homogeneous of degree zero in each argument and the two scaling directions are transversal to $\mathcal{M}$, stationarity on $\mathcal{M}$ is equivalent to stationarity on $\mathcal{U}$, and $\langle \Phi_0 | (1+\Lambda) e^{-T} e^{T} \Phi_0 \rangle = 1$ shows that $\mathcal{L}$ is the restriction. A fully rigorous proof needs holomorphic calculus in finite dimensions, the transversality lemma for constrained stationarity of homogeneous functions, and the parametrization theorem.

## Sources

- [J. Arponen, Variational principles and linked-cluster exp S expansions for static and dynamic many-body problems, Ann. Phys. 151 (1983) 311-382](https://doi.org/10.1016/0003-4916%2883%2990284-1)
- [A. Laestadius and S. Kvaal, Analysis of the extended coupled-cluster method in quantum chemistry, SIAM J. Numer. Anal. 56 (2018) 660-683](https://doi.org/10.1137/17M1116611)
