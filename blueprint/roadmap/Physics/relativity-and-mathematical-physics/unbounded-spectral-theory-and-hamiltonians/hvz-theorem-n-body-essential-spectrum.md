# HVZ theorem for the essential spectrum of N-body Hamiltonians

The essential spectrum of an $N$-body Schrödinger Hamiltonian with decaying pair potentials is the half-line $[\Sigma, \infty)$, where $\Sigma$ is the lowest energy among all decompositions into at least two non-interacting clusters.

Consider $N \ge 2$ particles in $\mathbb{R}^d$ ($d \ge 1$) with positive masses $m_1, \dots, m_N > 0$ after removing the center-of-mass motion, acting on $L^2(X)$ where $X = \{x \in (\mathbb{R}^d)^N : \sum_{j=1}^N m_j x_j = 0\}$ carries the mass-weighted inner product. Let the interaction be $V(x) = \sum_{1 \le i < j \le N} V_{ij}(x_i - x_j)$, where each pair potential $V_{ij} : \mathbb{R}^d \to \mathbb{R}$ is relatively $(-\Delta_{\mathbb{R}^d})$-compact (for example, $V_{ij} \in L^p(\mathbb{R}^d) + (L^\infty)_0(\mathbb{R}^d)$ with $p \ge 2$, $p > d/2$, which includes all three-dimensional Coulomb interactions).

For every cluster decomposition $a = \{C_1, \dots, C_k\}$ partitioning $\{1, \dots, N\}$ into $k = \#(a) \ge 2$ nonempty clusters, write $H^a = H - I_a$ for the cluster Hamiltonian obtained by dropping all inter-cluster interactions $I_a = \sum_{(i, j) \not\sim_a} V_{ij}(x_i - x_j)$ and removing total center-of-mass kinetic energy.

**Theorem (Hunziker–van Winter–Zhislin).** The $N$-body Hamiltonian $H = -\Delta_X + V$ is self-adjoint on $H^2(X)$ and its essential spectrum is the closed half-line

$$
\sigma_{\mathrm{ess}}(H) = [\Sigma, \infty), \qquad \Sigma = \min_{\#(a) \ge 2} \inf \sigma(H^a).
$$

## Depends on

- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](weyl-essential-spectrum-invariance-unbounded.md)

## Proof depends on

- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](weyl-essential-spectrum-invariance-unbounded.md)
- [Persson's theorem for the bottom of the essential spectrum](persson-essential-spectrum-formula.md)
- [Kato's theorem on self-adjointness of atomic Schrödinger Hamiltonians](kato-self-adjointness-of-atomic-schrodinger-hamiltonians.md)

## Expansion

Break this node into: (1) center-of-mass and cluster-coordinate orthogonal decomposition $X = X^a \oplus X_a$ and tensor-product splitting $H^a = H^a_{\mathrm{int}} \otimes I + I \otimes (-\Delta_{X_a})$; (2) the IMS localization formula $H = \sum_j J_j H J_j - \sum_j |\nabla J_j|^2$ for a smooth Ruelle–Simon partition of unity subordinate to two-cluster cones; (3) the lower bound $\inf \sigma_{\mathrm{ess}}(H) \ge \Sigma$ via Persson's formula and IMS localization; and (4) the Weyl-sequence construction proving $[\Sigma, \infty) \subseteq \sigma_{\mathrm{ess}}(H)$ by translating bound states of a minimizing cluster decomposition far apart.

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, Academic Press, 1978 (ISBN 978-0-12-585004-9).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 11, §11.2, Theorem 11.2 (HVZ), for atoms, with the Hamiltonian (11.6).
- H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, corrected 2nd printing (orig. 1987), Springer, 2008. https://doi.org/10.1007/978-3-540-77522-5, Chapter 3, §3.3 (the HVZ theorem), p. 32.
- J. Dereziński and C. Gérard, *Scattering Theory of Classical and Quantum N-Particle Systems*, Texts and Monographs in Physics, Springer, 1997. https://doi.org/10.1007/978-3-662-03403-3, Chapter 6, §6.2 (HVZ theorem), p. 276.
