# Global attractor conjecture without catalysis

This page concerns Horn's global attractor conjecture for complex-balanced mass-action systems, for networks that are not catalytic. The conjecture asks whether every positive trajectory converges to a complex-balanced equilibrium in its invariant polyhedron.

**Setting.** A chemical reaction network (CRN) on $s$ species is a finite directed graph $G$ on complexes $1, \dots, n$, each labeled by a distinct monomial $\psi_i(x) = \prod_{j=1}^s x_j^{y_{ij}}$ with nonnegative integer exponents $y_{ij}$; its edges $(i,j)$ are the reactions. It is *weakly reversible* if every connected component is strongly connected. With positive rate constants $k$ it defines the mass-action system $\dot x = \psi(x) A_k Y$, where $\psi = (\psi_1, \dots, \psi_n)$, $A_k$ is the $n \times n$ matrix with entry $k(i,j)$ at $(i,j)$ for every reaction $(i,j)$, zero at the other off-diagonal positions, and zero row sums, and $Y = (y_{ij})$ is the $n \times s$ matrix of exponents. Its trajectories stay in the invariant polyhedra $P_x = (x + S)\cap\mathbb{R}^s_{\ge0}$, where the stoichiometric subspace $S$ is the span of the reaction vectors $y_j - y_i$ over reactions $(i,j)$, and $y_i$ is the $i$-th row of $Y$.

- The mass-action system is *complex-balanced* if there is $x_0 \in \mathbb{R}^s_{>0}$ with $\psi(x_0) A_k = 0$. A *complex-balanced equilibrium* is a point $x^* \in \mathbb{R}^s_{>0}$ with $\psi(x^*) A_k = 0$. Complex-balanced systems are weakly reversible.
- An invariant polyhedron $P$ is *positive* if it meets $\mathbb{R}^s_{>0}$. A *positive trajectory* in $P$ is a solution $x(t)$ with $x(0) \in P \cap \mathbb{R}^s_{>0}$. The point $x^*$ *attracts* it if $\lim_{t\to\infty} x(t) = x^*$.
- A *monic monomial* is $\prod_{j=1}^s x_j^{a_j}$ with $a \in \mathbb{Z}^s_{\ge0}$ (including $1$). $\gcd(M,N)$ is the greatest monic monomial dividing both $M$ and $N$.
- The **event-graph** $\overline G$ has all monic monomials as vertices and edges $(N\psi_i, N\psi_j)$ for every reaction $(i,j)$ and monomial $N$ (a reaction can fire in the presence of bystander molecules $N$). Two vertices are *path-connected* if a path of edges of $\overline G$ joins them.
- A weakly reversible $G$ is **catalytic** if there are path-connected $M, N$ in $\overline G$ such that $M/\gcd(M,N)$ and $N/\gcd(M,N)$ are not path-connected: the common factor $\gcd(M,N)$ is a catalyst that switches a reaction pathway on. It is *non-catalytic* otherwise.

**Theorem.** Horn's global attractor conjecture holds for non-catalytic complex-balanced mass-action systems: each positive invariant polyhedron contains a complex-balanced equilibrium that attracts every positive trajectory in it.

## Depends on

- [Complex-balanced concentrations](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)
- [Horn–Jackson](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced-of-mass-action-field.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Proof depends on

- [Non-catalytic weakly reversible CRNs persist](non-catalytic-weakly-reversible-crns-persist.md)
- [Horn–Jackson: one equilibrium per compatibility class](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Expansion

Non-catalytic networks have no critical siphons. The Angeli–De Leenheer–Sontag theorem (no critical siphons implies persistence for weakly reversible networks) then gives persistence, as in [Non-catalytic weakly reversible CRNs persist](non-catalytic-weakly-reversible-crns-persist.md), and this result follows from persistence.

## Sources

- Manoj Gopalkrishnan, "Catalysis in Reaction Networks", Bulletin of Mathematical Biology 73 (2011), 2962–2982, <https://doi.org/10.1007/s11538-011-9655-3>; numbering as in arXiv:1006.3627v3: Corollary 4.3.
