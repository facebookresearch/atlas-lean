# Nagaoka Ferromagnetism in the Infinite-U Hubbard Model

In the infinite-repulsion Hubbard model on a finite lattice with one hole relative to half filling, non-negative hopping and Tasaki's connectivity condition, every ground state has maximal total spin and the ground states form a single spin multiplet.

Let $\Lambda$ be a finite set with $|\Lambda|\ge3$ and let $t_{xy}=t_{yx}\ge0$ for $x\neq y$ in $\Lambda$. The infinite-$U$ Hubbard model is

$$
H=P_0\Big(\sum_{x\neq y}\sum_{\sigma}t_{xy}\,c^{\dagger}_{x,\sigma}c_{y,\sigma}\Big)P_0 ,
$$

where $P_0$ projects onto states with no doubly occupied site. Fix the electron number $N_e=|\Lambda|-1$ and $S^z_{\rm tot}=M$. A configuration is the position of the hole together with a spin assignment to the other sites. Tasaki's connectivity condition requires that, for every $M$, any two configurations with the same $M$ are joined by a chain of single hole moves $y\to x$ along bonds with $t_{xy}>0$; Tasaki showed that it holds for many standard lattices built from short loops, such as sufficiently large finite pieces of the triangular, square and simple cubic lattices.

**Theorem.** Under these hypotheses every ground state of $H$ in the $N_e$-electron space has total spin

$$
S_{\rm tot}=\frac{N_e}{2}=\frac{|\Lambda|-1}{2},
$$

and the ground-state space is exactly one multiplet, of dimension $2S_{\rm tot}+1=|\Lambda|$.

The sign condition is essential: in the convention above, $t_{xy}\ge0$ is required; on a bipartite lattice whose hoppings all have the same sign, the gauge transformation $c_{x,\sigma}\mapsto -c_{x,\sigma}$ on one sublattice reverses all of them at once, so the theorem applies equally when $t_{xy}\le 0$ for all $x\neq y$.

## Context

Nagaoka's theorem is the first rigorous example of saturated ferromagnetism produced purely by electron correlation and kinetic motion, with no exchange interaction in the Hamiltonian; it is a basic reference point for itinerant magnetism in narrow-band materials.

## Depends on

None.

## Proof depends on

None.

## Expansion

Order the creation operators by site and attach to each configuration a sign depending on the hole position so that every off-diagonal element of $H$ equals $-t_{xy}\le0$ in the resulting basis. The connectivity condition makes $H$ irreducible on each $M$-sector, so Perron–Frobenius gives a unique sector ground state with strictly positive coefficients. The fully polarized sector is a one-hole hopping problem; lowering its ground state with $S^-_{\rm tot}$, which commutes with $H$, produces in every $M$-sector an eigenvector with positive coefficients, so it overlaps and therefore coincides with the sector ground state. Prerequisites are the explicit fermionic sign bookkeeping for one-hole configurations, Perron–Frobenius for irreducible matrices, and verification of the connectivity condition for concrete lattices.

## Sources

- Y. Nagaoka, Ferromagnetism in a narrow, almost half-filled s band, Phys. Rev. 147 (1966) 392–405. [doi:10.1103/PhysRev.147.392](https://doi.org/10.1103/PhysRev.147.392)
- H. Tasaki, Extension of Nagaoka's theorem on the large-U Hubbard model, Phys. Rev. B 40 (1989) 9192–9193. [doi:10.1103/PhysRevB.40.9192](https://doi.org/10.1103/PhysRevB.40.9192)
