# Lieb–Mattis Energy-Level Ordering for Bipartite Heisenberg Antiferromagnets

For a connected bipartite Heisenberg magnet with antiferromagnetic couplings between sublattices and ferromagnetic couplings within them, the ground state has total spin $|S_A-S_B|$, is unique up to spin degeneracy, and the lowest energy grows strictly with total spin above that value.

Let $\Lambda=A\sqcup B$ be a finite vertex set, and attach to each $x\in\Lambda$ a spin of magnitude $s_x\in\{\tfrac12,1,\tfrac32,\dots\}$ with spin operators $\mathbf S_x$. Let $J_{xy}=J_{yx}\in\mathbb R$ for $x\neq y$ and

$$
H=\sum_{\{x,y\}}J_{xy}\,\mathbf S_x\cdot\mathbf S_y .
$$

Assume $J_{xy}\ge0$ whenever $x$ and $y$ lie in different sublattices, $J_{xy}\le0$ whenever they lie in the same sublattice, and that the graph with edge set $\{\{x,y\}:J_{xy}\neq0\}$ is connected. Put $S_A=\sum_{x\in A}s_x$, $S_B=\sum_{x\in B}s_x$ and $S_0=|S_A-S_B|$. For each admissible total spin $S$ let $E(S)$ be the lowest eigenvalue of $H$ on the subspace with $\mathbf S_{\rm tot}^2=S(S+1)$.

**Theorem.** The ground-state energy of $H$ equals $E(S_0)$; the ground states form a single multiplet of total spin $S_0$, of dimension $2S_0+1$; and for every admissible $S\ge S_0$,

$$
E(S+1)>E(S).
$$

Moreover, for each such $S$ the eigenvalue $E(S)$ is attained by a single multiplet.

## Context

The theorem fixes the ground-state spin of antiferromagnets and ferrimagnets on bipartite lattices, explaining, for example, singlet ground states of even alternant structures and high-spin ground states of unbalanced ones; it is the spin-model counterpart of Hund-type rules for alternant molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

Work in the eigenbasis of the $S^z_x$ and fix $M=S^z_{\rm tot}$. Multiplying basis vectors by the Marshall sign $(-1)^{\sum_{x\in A}(s_x-m_x)}$ makes every off-diagonal matrix element of $H$ non-positive, and connectivity makes the restricted matrix irreducible, so by Perron–Frobenius each $M$-sector has a unique ground state with strictly positive coefficients. The same holds for the reference Hamiltonian $\mathbf S_A\cdot\mathbf S_B$, whose sector ground state has total spin $\max(|M|,S_0)$; positive vectors have nonzero overlap, and both ground states commute with $\mathbf S_{\rm tot}^2$, so they share total spin $\max(|M|,S_0)$. Since the sector $M=S$ contains all multiplets of spin at least $S$, uniqueness yields the strict ordering for $S\ge S_0$. Prerequisites are the Perron–Frobenius theorem for irreducible symmetric matrices, angular-momentum addition for the reference model, and the Marshall gauge computation.

## Sources

- E. Lieb, D. Mattis, Ordering energy levels of interacting spin systems, J. Math. Phys. 3 (1962) 749–751. [doi:10.1063/1.1724276](https://doi.org/10.1063/1.1724276)
