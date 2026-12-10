# Gapped family of lattice Hamiltonians

This page defines when a family of translation-invariant lattice Hamiltonians, indexed by system size, is called gapped. The definition is about how the lowest eigenvalue and the next eigenvalue behave for all large sizes.

For $L\in\mathbb N$ with $L\ge 2$, let $\Lambda(L)=\{1,\dots,L\}^2$ be the set of sites of a square lattice of side $L$. Let $\{H^{\Lambda(L)}\}_{L\in\mathbb N}$ be a family of [translation-invariant lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md). Each $H^{\Lambda(L)}$ is the Hermitian operator on the lattice $\Lambda(L)$ that is built from the same nearest-neighbour and on-site interactions at every site. Its eigenvalues (energy levels) are $\lambda_0(H^{\Lambda(L)})\le\lambda_1(H^{\Lambda(L)})\le\cdots$, listed in non-decreasing order. The smallest eigenvalue $\lambda_0(H^{\Lambda(L)})$ is the ground-state energy. It is non-degenerate when its eigenspace has dimension one. The spectral gap is $\Delta(H^{\Lambda(L)})=\lambda_1(H^{\Lambda(L)})-\lambda_0(H^{\Lambda(L)})$.

**Definition.** The family $\{H^{\Lambda(L)}\}$ is *gapped* if there are a constant $\gamma>0$ and a size $L_0$ such that for all $L>L_0$ the eigenvalue $\lambda_0(H^{\Lambda(L)})$ is non-degenerate and $\Delta(H^{\Lambda(L)})\ge\gamma$; one then says that the spectral gap is at least $\gamma$.

Gapped is not the negation of [gapless](gapless-family-of-lattice-hamiltonians.md). A family whose gap closes without the spectrum becoming dense is neither. A persistently degenerate ground state rules out gappedness. The same definition is used for chains, indexed by the chain length, and for families with plaquette interactions.

## Depends on

- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)

## Proof depends on

None.

## Sources

- T. Cubitt, D. Perez-Garcia and M. M. Wolf, "Undecidability of the spectral gap", *Forum of Mathematics, Pi* 10, e14, 2022, doi:[10.1017/fmp.2021.15](https://doi.org/10.1017/fmp.2021.15); read in arXiv:1502.04573v5 ([arXiv](https://arxiv.org/abs/1502.04573v5)), whose numbering is used: Section 1.1, Definition 1 (Gapped).
