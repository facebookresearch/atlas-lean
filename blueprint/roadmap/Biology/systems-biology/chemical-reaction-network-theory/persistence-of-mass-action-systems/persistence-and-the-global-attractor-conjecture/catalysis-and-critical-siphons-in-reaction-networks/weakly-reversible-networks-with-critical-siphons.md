# Weakly reversible networks with critical siphons are catalytic

This page concerns weakly reversible chemical reaction networks. It asks what a critical siphon implies about catalytic reaction pathways in the network. A critical siphon is a set of species whose absence is forward invariant and still stoichiometrically compatible with a positive state.

**Setting.** A chemical reaction network (CRN) on $s$ species is a finite directed graph $G$ on complexes $1, \dots, n$, each labeled by a distinct monomial $\psi_i(x) = \prod_{j=1}^s x_j^{y_{ij}}$ with nonnegative integer exponents $y_{ij}$; its edges $(i,j)$ are the reactions. It is *weakly reversible* if every connected component is strongly connected. With positive rate constants $k$ it defines the mass-action system $\dot x = \psi(x) A_k Y$, where $\psi = (\psi_1, \dots, \psi_n)$, $A_k$ is the $n \times n$ matrix with entry $k(i,j)$ at $(i,j)$ for every reaction $(i,j)$, zero at the other off-diagonal positions, and zero row sums, and $Y = (y_{ij})$ is the $n \times s$ matrix of exponents. Its trajectories stay in the invariant polyhedra $P_x = (x + S)\cap\mathbb{R}^s_{\ge0}$, where the stoichiometric subspace $S$ is the span of the reaction vectors $y_j - y_i$ over reactions $(i,j)$, and $y_i$ is the $i$-th row of $Y$.

- A *monic monomial* is $\prod_{j=1}^s x_j^{a_j}$ with $a \in \mathbb{Z}^s_{\ge0}$ (including $1$). $\gcd(M,N)$ is the greatest monic monomial dividing both $M$ and $N$.
- The **event-graph** $\overline G$ has all monic monomials as vertices and edges $(N\psi_i, N\psi_j)$ for every reaction $(i,j)$ and monomial $N$ (a reaction can fire in the presence of bystander molecules $N$). Two vertices are *path-connected* if a path of edges of $\overline G$ joins them.
- $G$ is **catalytic** if there are path-connected $M, N$ in $\overline G$ such that $M/\gcd(M,N)$ and $N/\gcd(M,N)$ are not path-connected: the common factor $\gcd(M,N)$ is a catalyst that switches a reaction pathway on.
- A nonempty $Z \subseteq [s] = \{1, \dots, s\}$ is a **siphon** if every reaction producing a species in $Z$ consumes some species in $Z$ (absence of $Z$ is forward invariant); it is **critical** if some $z \ge 0$ with zero set exactly $Z$ has invariant polyhedron $P_z$ meeting $\mathbb{R}^s_{>0}$.

**Theorem.** Every weakly reversible CRN with a critical siphon is catalytic.

## Depends on

- [Is Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Complex-balanced concentrations](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)
- [Horn–Jackson: one equilibrium per compatibility class](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)

## Expansion

If $Z$ is a critical siphon, take a boundary point $z$ with zero set $Z$ that is stoichiometrically compatible with a positive point $x$. Compatibility gives a linear relation between the monomials of $z$-supported and positive states, and weak reversibility turns it into a path in the event-graph between monomials $M, N$ that share all the non-$Z$ variables. Dividing out the common factor leaves monomials in the $Z$ species alone, which cannot be connected because the absence of $Z$ is forward invariant; so the shared factor acts as a catalyst. The definition captures pathways such as $x + y \to p$, $p + q \to x + z$, where $x$ is regenerated: synthetic DNA strand-displacement amplifiers are catalytic in this sense and do have critical siphons.

## Sources

- Manoj Gopalkrishnan, "Catalysis in Reaction Networks", Bulletin of Mathematical Biology 73 (2011), 2962–2982, <https://doi.org/10.1007/s11538-011-9655-3>; numbering as in arXiv:1006.3627v3: Theorem 4.1.
