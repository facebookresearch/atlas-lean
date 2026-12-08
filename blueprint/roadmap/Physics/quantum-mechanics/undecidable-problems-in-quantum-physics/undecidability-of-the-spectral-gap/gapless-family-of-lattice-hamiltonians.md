# Gapless family of lattice Hamiltonians

This page defines when a family of translation-invariant lattice Hamiltonians, indexed by system size, is called gapless. The definition is about how densely the spectrum fills an interval above the ground-state energy as the size grows.

For $L\in\mathbb N$ with $L\ge 2$, let $\Lambda(L)=\{1,\dots,L\}^2$ be the set of sites of a square lattice of side $L$. Let $\{H^{\Lambda(L)}\}_{L\in\mathbb N}$ be a family of [translation-invariant lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md). Each $H^{\Lambda(L)}$ is the Hermitian operator on the lattice $\Lambda(L)$ that is built from the same nearest-neighbour and on-site interactions at every site. The spectrum of $H^{\Lambda(L)}$ is its set of eigenvalues (energy levels) $\lambda_0(H^{\Lambda(L)})\le\lambda_1(H^{\Lambda(L)})\le\cdots$, listed in non-decreasing order. The smallest eigenvalue $\lambda_0(H^{\Lambda(L)})$ is the ground-state energy.

**Definition.** The family $\{H^{\Lambda(L)}\}$ is *gapless* if there is a constant $c>0$ such that for every $\varepsilon>0$ there is an $L_0$ for which, for all $L>L_0$, every point of $[\lambda_0(H^{\Lambda(L)}),\lambda_0(H^{\Lambda(L)})+c]$ lies within distance $\varepsilon$ of the spectrum of $H^{\Lambda(L)}$.

Gapless is not the negation of [gapped](gapped-family-of-lattice-hamiltonians.md). A family whose gap closes without the spectrum becoming dense is neither. A persistently degenerate ground state does not rule out gaplessness. Tensoring every site of a gapless family with an extra spin on which all interactions act as the identity leaves the set of energy levels unchanged, so the family stays gapless, while its ground state becomes degenerate. The same definition is used for chains, indexed by the chain length, and for families with plaquette interactions.

## Depends on

- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)

## Proof depends on

None.

## Sources

- T. Cubitt, D. Perez-Garcia and M. M. Wolf, "Undecidability of the spectral gap", *Forum of Mathematics, Pi* 10, e14, 2022, doi:[10.1017/fmp.2021.15](https://doi.org/10.1017/fmp.2021.15); read in arXiv:1502.04573v5 ([arXiv](https://arxiv.org/abs/1502.04573v5)), whose numbering is used: Section 1.1, Definition 2 (Gapless).
