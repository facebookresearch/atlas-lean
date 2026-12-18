# Lieb–Mattis Theorem: No Ferromagnetism in One Dimension

For interacting electrons on a line segment with spin-independent kinetic energy and any bounded symmetric spin-independent interaction, the lowest energy strictly increases with total spin, so the ground state has minimal spin and one-dimensional ferromagnetism is impossible.

Let $\ell>0$, $N\ge2$, and let $V:[0,\ell]^{N}\to\mathbb R$ be bounded, measurable and symmetric under permutations of its arguments. On antisymmetric wavefunctions in $L^{2}\big(([0,\ell]\times\{\uparrow,\downarrow\})^{N}\big)$ with Dirichlet boundary conditions at $0$ and $\ell$, consider

$$
H=-\frac{\hbar^{2}}{2m}\sum_{i=1}^{N}\frac{\partial^{2}}{\partial x_i^{2}}+V(x_1,\dots,x_N),
$$

which acts trivially on spins and commutes with the total spin $\mathbf S_{\rm tot}$. For each admissible total spin $S\in\{S_{\min},S_{\min}+1,\dots,N/2\}$, with $S_{\min}=0$ for even $N$ and $S_{\min}=\tfrac12$ for odd $N$, let $E(S)$ be the lowest eigenvalue of $H$ on the subspace with $\mathbf S_{\rm tot}^{2}=S(S+1)$.

**Theorem.** For all admissible $S<S'$,

$$
E(S)<E(S').
$$

In particular every ground state of $H$ has total spin $S_{\min}$, and no ground state is ferromagnetic.

## Context

The theorem shows that ferromagnetism of itinerant electrons cannot occur in strictly one-dimensional systems with spin-independent forces, a constraint relevant to conjugated chains, quantum wires and models of one-dimensional conductors.

## Depends on

None.

## Proof depends on

None.

## Expansion

Spin eigenfunctions of total spin $S$ correspond to spatial wavefunctions with prescribed permutation symmetry given by Young diagrams with at most two columns; the bosonic (symmetric) problem has a unique positive ground state on the ordered region $x_1<\dots<x_N$. One shows that the lowest energy in the symmetry class of spin $S$ is attained by a wavefunction that is positive on the region where coordinates are ordered according to the corresponding Young tableau, and a comparison argument based on the nodal structure gives $E(S)\le E(S+1)$. Strictness uses the boundedness of $V$: a strictly positive ground state on a larger connected region cannot vanish on an internal hyperplane $x_i=x_j$, so equality would contradict the Perron–Frobenius (Harnack) positivity of the ground state. Prerequisites are the representation theory of the symmetric group linking spin $S$ to permutation symmetry, the Dirichlet variational principle on polyhedral regions, strict positivity of ground states of Schrödinger operators with bounded potentials, and unique continuation.

## Sources

- E. Lieb, D. Mattis, Theory of ferromagnetism and the ordering of electronic energy levels, Phys. Rev. 125 (1962) 164–172. [doi:10.1103/PhysRev.125.164](https://doi.org/10.1103/PhysRev.125.164)
