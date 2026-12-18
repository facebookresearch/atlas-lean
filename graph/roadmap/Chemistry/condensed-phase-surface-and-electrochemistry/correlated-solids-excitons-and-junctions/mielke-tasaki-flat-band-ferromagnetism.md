# Mielke–Tasaki Flat-Band Ferromagnetism

If the lowest single-electron level of a Hubbard model is degenerate and the electron number equals that degeneracy, then for every repulsion $U>0$ the ground states have maximal total spin and form one multiplet, provided the projector onto the flat band is irreducible.

Let $\Lambda$ be a finite set, $T=(t_{xy})_{x,y\in\Lambda}$ a real symmetric matrix, and

$$
H=\sum_{x,y\in\Lambda}\sum_{\sigma}t_{xy}\,c^{\dagger}_{x,\sigma}c_{y,\sigma}+U\sum_{x\in\Lambda}n_{x,\uparrow}n_{x,\downarrow},\qquad U>0 .
$$

Let $\varepsilon_0$ be the smallest eigenvalue of $T$, of multiplicity $D\ge1$, and let $\rho=(\rho_{xy})$ be the orthogonal projector of $\mathbb C^{\Lambda}$ onto its eigenspace. Call $\rho$ irreducible if no nontrivial partition $\Lambda=\Lambda_1\sqcup\Lambda_2$ has $\rho_{xy}=0$ for all $x\in\Lambda_1$, $y\in\Lambda_2$. Fix the electron number $N_e=D$.

**Theorem.** The ground-state energy of $H$ is $D\varepsilon_0$. If $\rho$ is irreducible, then every ground state has total spin

$$
S_{\rm tot}=\frac{D}{2},
$$

and the ground-state space is a single multiplet of dimension $D+1$. Conversely, if $\rho$ is reducible, there are ground states with $S_{\rm tot}<D/2$.

Mielke's line-graph models are the case where $T$ is the adjacency matrix of the line graph of a connected graph $G$ with $V$ vertices and $E$ edges: then $\varepsilon_0=-2$ and $D=E-V+1$ if $G$ is bipartite, $D=E-V$ otherwise, and the irreducibility condition holds, for instance, when $G$ is two-connected. Tasaki's decorated lattices provide further families with an exactly flat lowest band.

## Context

Flat-band ferromagnetism shows that saturated ferromagnetism arises for any positive repulsion when kinetic energy is quenched, a mechanism discussed for kagome-type and decorated organic and inorganic lattices; a later theorem of Tasaki shows its stability when the band acquires small dispersion and $U$ is large.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $U\sum n_{x\uparrow}n_{x\downarrow}\ge0$ and the kinetic term is bounded below by $N_e\varepsilon_0$, the energy is at least $D\varepsilon_0$, and the fully polarized state filling the flat band attains it. A state of energy $D\varepsilon_0$ must lie in the many-electron space built from flat-band orbitals and be annihilated by every $c_{x\downarrow}c_{x\uparrow}$. Writing such a state in a basis of flat-band orbitals localized via $\rho$, the no-double-occupancy constraint forces symmetry of the spin wavefunction across any pair of sites linked by a nonzero $\rho_{xy}$; irreducibility propagates this symmetry to all electrons, giving total spin $D/2$. Prerequisites are the second-quantized lower bound by the single-particle spectrum, the localized-basis construction for $\rho$, the symmetrization lemma, and the spectral computation for line-graph adjacency matrices.

## Sources

- A. Mielke, Ferromagnetism in the Hubbard model on line graphs and further considerations, J. Phys. A 24 (1991) 3311–3321. [doi:10.1088/0305-4470/24/14/018](https://doi.org/10.1088/0305-4470/24/14/018)
- A. Mielke, H. Tasaki, Ferromagnetism in the Hubbard model: examples from models with degenerate single-electron ground states, Commun. Math. Phys. 158 (1993) 341–371. [doi:10.1007/BF02108079](https://doi.org/10.1007/BF02108079)
