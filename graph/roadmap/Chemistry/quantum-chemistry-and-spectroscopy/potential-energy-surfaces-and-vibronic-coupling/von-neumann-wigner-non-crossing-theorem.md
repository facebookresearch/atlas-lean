# Von Neumann–Wigner non-crossing theorem

A generic one-parameter family of real symmetric matrices has no repeated eigenvalue: the $C^1$ curves that avoid every degeneracy form an open and dense set.

Let $\mathcal S_n$ be the real vector space of real symmetric $n\times n$ matrices, $n\ge2$, with any norm, and let $\Sigma_{\mathbb R}\subset\mathcal S_n$ be the matrices with a repeated eigenvalue. Give $C^1([0,1],\mathcal S_n)$ the norm $\|\gamma\|_{C^1}=\max_{t}\|\gamma(t)\|+\max_t\|\gamma'(t)\|$. Then the set of $\gamma\in C^1([0,1],\mathcal S_n)$ with $\gamma([0,1])\cap\Sigma_{\mathbb R}=\emptyset$ is open and dense in $C^1([0,1],\mathcal S_n)$.

Molecular reading: for a time-reversal-invariant spin-free electronic Hamiltonian, represented by a real symmetric matrix in a real basis, adiabatic surfaces of the same symmetry generically intersect along seams of codimension $2$ in nuclear configuration space, and generically never along a one-parameter path such as a diatomic internuclear distance. If a symmetry forces the coupling matrix element between two states to vanish (states of different symmetry), crossings of codimension $1$ occur; without time-reversal symmetry the codimension is $3$.

## Context

Graduate quantum chemistry. This is the rigorous content of the non-crossing rule for diatomic potential curves; for polyatomic molecules with at least two internal coordinates degeneracies do occur, as [conical intersections](teller-conical-intersection-normal-form.md).

## Depends on

- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Von Neumann–Wigner codimension count for eigenvalue degeneracies](von-neumann-wigner-codimension-count.md)

## Expansion

Openness: $\Sigma_{\mathbb R}$ is closed and $\gamma([0,1])$ is compact, so a curve avoiding $\Sigma_{\mathbb R}$ keeps a positive distance from it, and so does every curve uniformly close to it. Density: by the codimension count, $\Sigma_{\mathbb R}$ is a finite union of submanifolds $S_j$ of codimension at least $2$. For a $C^1$ curve $\gamma$ and $A\in\mathcal S_n$, the curve $\gamma+A$ meets $S_j$ exactly when $A$ lies in the image of the $C^1$ map $[0,1]\times S_j\to\mathcal S_n$, $(t,M)\mapsto M-\gamma(t)$, whose domain has dimension at most $\dim\mathcal S_n-1$; that image has Lebesgue measure zero, so arbitrarily small constant perturbations $A$ remove every intersection. A good expansion adds a page for the fact that a $C^1$ map from a manifold of dimension less than $d$ into $\mathbb R^d$ has an image of Lebesgue measure zero.

## Sources

- J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen Prozessen*, Physikalische Zeitschrift 30 (1929) 467–470; reprinted in *The Collected Works of Eugene Paul Wigner*, Springer, 1993, pp. 294–297, <https://doi.org/10.1007/978-3-662-02781-3_20>.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989, Appendix 10 (multiplicities of characteristic frequencies, and ellipsoids depending on parameters), <https://doi.org/10.1007/978-1-4757-2063-1>.
