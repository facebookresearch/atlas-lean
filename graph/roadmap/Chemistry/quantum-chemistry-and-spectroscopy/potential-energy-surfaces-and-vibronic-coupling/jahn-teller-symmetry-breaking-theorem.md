# Jahn–Teller symmetry-breaking theorem for nonlinear molecules

At a symmetric nonlinear nuclear configuration, an orbitally degenerate electronic level that is not a Kramers degeneracy always admits a symmetry-allowed linear coupling to a non-totally-symmetric vibration; when that coupling is nonzero, the symmetric configuration is not a minimum of the lowest sheet.

Setting. Let $R_0\in\mathbb R^{3K}$ be a configuration of $K\ge3$ nuclei, not all on one line, with point group $G\subset O(3)$ (the stabilizer of $R_0$ up to permutations of identical nuclei). Let $Q$ denote the internal mode space at $R_0$ (displacements orthogonal to infinitesimal translations and rotations), carrying the internal mode representation $\Gamma_{\mathrm{int}}$ of $G$, and let $Q=Q_0\oplus Q_{\mathrm{ns}}$ split it into its totally symmetric isotypic part and the sum of the other isotypic components. Let $\{H_e(R)\}$ be a real spin-free electronic Hamiltonian (no magnetic field, no spin–orbit coupling) on a real Hilbert space, equivariant: $H_e(gR)=U(g)H_e(R)U(g)^{-1}$ for an orthogonal representation $U$ of $G$. Assume that for every $q\in Q$ the family $t\mapsto H_e(R_0+tq)$ is a holomorphic family of type (A) near $t=0$ with derivative $V(q)$ at $t=0$ depending linearly on $q$. Let $E_0$ be an isolated eigenvalue of $H_e(R_0)$ of finite multiplicity $d\ge2$ whose eigenspace $W$ is irreducible as a real representation $\Gamma$ of $G$, and let $P_W$ be its orthogonal projector.

1. (Linear coupling.) The linear vibronic coupling $L(q)=P_WV(q)P_W$, a real symmetric operator on $W$, is $G$-equivariant: $L(gq)=U(g)L(q)U(g)^{-1}$. Every $G$-invariant symmetric operator on $W$ is a multiple of the identity, so $L(q)$ is scalar for $q\in Q_0$ and traceless for $q\in Q_{\mathrm{ns}}$.
2. (Jahn–Teller.) For every such $R_0$ and $\Gamma$, the symmetric square $[\Gamma^2]$ minus its totally symmetric part, the representation on traceless symmetric operators on $W$, shares an irreducible constituent with $\Gamma_{\mathrm{int}}$; equivalently, nonzero $G$-equivariant linear maps $Q_{\mathrm{ns}}\to\operatorname{Sym}_0(W)$ exist, so symmetry never forces $L|_{Q_{\mathrm{ns}}}=0$.
3. (Instability.) If $L(q)\ne0$ for some $q\in Q_{\mathrm{ns}}$, let $\mu_{\min}(q)$ and $\mu_{\max}(q)$ be the smallest and largest eigenvalues of $L(q)$; since $L(q)$ is nonzero, symmetric and traceless, $\mu_{\min}(q)<0<\mu_{\max}(q)$. The lowest eigenvalue $E_-(R)$ of $H_e(R)$ near $E_0$ satisfies $E_-(R_0+tq)=E_0+t\,\mu_{\min}(q)+o(t)$ as $t\to0^+$ and $E_-(R_0+tq)=E_0+t\,\mu_{\max}(q)+o(t)$ as $t\to0^-$. Hence $R_0$ is not a local minimum of the lowest adiabatic sheet emanating from $E_0$: the sheet is not differentiable at $R_0$ and decreases strictly along both $q$ and $-q$.

Linear configurations are excluded (Renner–Teller), and Kramers doublets of odd-electron systems are not covered, since with spin the time-reversal degeneracy is not removed by any distortion.

## Context

Graduate spectroscopy and inorganic chemistry; explains the distortions of octahedral $\mathrm{Cu^{II}}$ complexes and of degenerate molecular ions. Part 2 is the group-theoretic content verified by Jahn and Teller for all point groups; the magnitude of the coupling in part 3 is not fixed by symmetry and is a genuine nondegeneracy hypothesis.

## Depends on

- [Internal-mode space of a molecule](../molecular-symmetry-and-vibrational-modes/internal-mode-space.md)
- [Internal-mode representation of a point group](../molecular-symmetry-and-vibrational-modes/internal-mode-representation.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Internal-mode representation of a point group](../molecular-symmetry-and-vibrational-modes/internal-mode-representation.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Expansion

Part 1: equivariance of $H_e$ and invariance of $W$ give the equivariance of $L$; Schur's lemma over $\mathbb R$ gives commutant $\mathbb R$, $\mathbb C$ or $\mathbb H$ for real, complex or quaternionic type, and in all cases its symmetric elements are real multiples of $I$. The trace $q\mapsto\operatorname{tr}L(q)$ is a $G$-invariant linear form and vanishes on $Q_{\mathrm{ns}}$. Part 2 is proved by enumeration over the cyclic, dihedral, cubic and icosahedral point groups, their real irreducible representations of dimension at least $2$, and the possible nonlinear configurations, computing characters of $[\Gamma^2]$ and of $\Gamma_{\mathrm{int}}$. Part 3: degenerate analytic perturbation theory for type (A) families gives eigenvalues $E_0+t\mu_i+o(t)$ with $\mu_i$ the eigenvalues of $L(q)$; a nonzero traceless symmetric operator has a negative smallest and a positive largest eigenvalue, and $L(-q)=-L(q)$. Needed: real representation theory of finite subgroups of $O(3)$, symmetric squares and their characters, the internal mode representation, and Kato's degenerate perturbation theory.

## Sources

- H. A. Jahn and E. Teller, *Stability of polyatomic molecules in degenerate electronic states - I—Orbital degeneracy*, Proceedings of the Royal Society of London. Series A 161 (1937) 220–235, <https://doi.org/10.1098/rspa.1937.0142>.
