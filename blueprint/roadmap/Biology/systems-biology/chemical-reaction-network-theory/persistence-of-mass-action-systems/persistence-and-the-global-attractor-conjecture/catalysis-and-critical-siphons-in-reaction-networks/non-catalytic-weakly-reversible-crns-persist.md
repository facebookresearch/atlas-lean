# Non-catalytic weakly reversible CRNs persist

This page concerns the long-term behavior of mass-action systems on weakly reversible reaction networks that are not catalytic. It asks whether a positive trajectory can approach the boundary of the nonnegative orthant, where some species is absent.

**Setting.** A chemical reaction network (CRN) on $s$ species is a finite directed graph $G$ on complexes $1, \dots, n$, each labeled by a distinct monomial $\psi_i(x) = \prod_{j=1}^s x_j^{y_{ij}}$ with nonnegative integer exponents $y_{ij}$; its edges $(i,j)$ are the reactions. It is *weakly reversible* if every connected component is strongly connected. With positive rate constants $k$ it defines the mass-action system $\dot x = \psi(x) A_k Y$, where $\psi = (\psi_1, \dots, \psi_n)$, $A_k$ is the $n \times n$ matrix with entry $k(i,j)$ at $(i,j)$ for every reaction $(i,j)$, zero at the other off-diagonal positions, and zero row sums, and $Y = (y_{ij})$ is the $n \times s$ matrix of exponents.

- A *monic monomial* is $\prod_{j=1}^s x_j^{a_j}$ with $a \in \mathbb{Z}^s_{\ge0}$ (including $1$). $\gcd(M,N)$ is the greatest monic monomial dividing both $M$ and $N$.
- The **event-graph** $\overline G$ has all monic monomials as vertices and edges $(N\psi_i, N\psi_j)$ for every reaction $(i,j)$ and monomial $N$ (a reaction can fire in the presence of bystander molecules $N$). Two vertices are *path-connected* if a path of edges of $\overline G$ joins them.
- $G$ is **catalytic** if there are path-connected $M, N$ in $\overline G$ such that $M/\gcd(M,N)$ and $N/\gcd(M,N)$ are not path-connected: the common factor $\gcd(M,N)$ is a catalyst that switches a reaction pathway on. It is *non-catalytic* otherwise.
- A *positive trajectory* is a solution $x : [0,\infty) \to \mathbb{R}^s_{>0}$ of the mass-action system. A point $y$ is an *$\omega$-limit point* of $x$ if $x(t_m) \to y$ along some increasing sequence of times $t_m \to \infty$. The *boundary of the orthant* is the set of points of $\mathbb{R}^s_{\ge0}$ with at least one zero coordinate.

**Theorem.** Every weakly reversible, non-catalytic CRN is persistent: for every choice of rate constants, no positive trajectory has an $\omega$-limit point on the boundary of the orthant.

## Depends on

- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Weakly reversible networks with critical siphons are catalytic](weakly-reversible-networks-with-critical-siphons.md)
- [Is Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Expansion

By [Weakly reversible networks with critical siphons are catalytic](weakly-reversible-networks-with-critical-siphons.md), non-catalytic networks have no critical siphons. The Angeli–De Leenheer–Sontag theorem (no critical siphons implies persistence for weakly reversible networks) then gives persistence.

## Sources

- Manoj Gopalkrishnan, "Catalysis in Reaction Networks", Bulletin of Mathematical Biology 73 (2011), 2962–2982, <https://doi.org/10.1007/s11538-011-9655-3>; numbering as in arXiv:1006.3627v3: Corollary 4.2.
