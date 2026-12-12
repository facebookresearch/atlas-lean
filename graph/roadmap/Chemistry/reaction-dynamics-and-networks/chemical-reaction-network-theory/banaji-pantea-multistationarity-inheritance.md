# Banaji–Pantea Inheritance of Nondegenerate Multistationarity

Multiple positive nondegenerate equilibria of a mass-action network persist under natural enlargements: adding a linearly dependent reaction, adding a new species with inflow and outflow, or splitting reactions through intermediate complexes in new species. Multistationarity is thus inherited from embedded subnetworks.

Let $\mathcal{R}$ be a reaction network on species $X=(X_1,\dots,X_n)$ with stoichiometric matrix $\Gamma\in\mathbb{R}^{n\times m}$ and stoichiometric subspace $S=\mathrm{im}\,\Gamma$. With mass-action rates $v_\kappa(x)$, $\kappa\in\mathbb{R}^m_{>0}$, the dynamics is $\dot x=\Gamma v_\kappa(x)$. A positive equilibrium $p$ is nondegenerate if the Jacobian $J(p)=\Gamma\,Dv_\kappa(p)$, which maps $S$ into $S$, restricts to an invertible linear map $S\to S$. Write $a\cdot X\to b\cdot X$ for the reaction with reactant complex $a\in\mathbb{Z}^n_{\ge 0}$ and product complex $b\in\mathbb{Z}^n_{\ge 0}$.

**Theorem.** Suppose that for some $\kappa$ the network $\mathcal{R}$ has $r\ge 1$ distinct nondegenerate positive equilibria in one positive stoichiometric compatibility class $(x_0+S)\cap\mathbb{R}^n_{>0}$. Let $\mathcal{R}'$ be obtained from $\mathcal{R}$ by one of the following operations.

- (E1) Adding a dependent reaction: add a reaction $a\cdot X\to b\cdot X$ not already in $\mathcal{R}$ with $b-a\in S$.
- (E2) Adding a new species with inflow and outflow: introduce a new species $Y$, add the reactions $0\to Y$ and $Y\to 0$, and optionally insert $Y$ with arbitrary nonnegative integer coefficients into the reactant and product complexes of existing reactions.
- (E3) Splitting reactions through intermediate complexes: for chosen reactions $a_i\cdot X\to b_i\cdot X$ $(i=1,\dots,m_0)$ of $\mathcal{R}$, replace each by the chain $a_i\cdot X\to c_i\cdot X+\beta_i\cdot Y\to b_i\cdot X$, where $Y$ is a list of $m_0+k$ new species $(k\ge 0)$, $c_i\in\mathbb{Z}^n_{\ge 0}$, $\beta_i\in\mathbb{Z}^{m_0+k}_{\ge 0}$, and the matrix $\beta=(\beta_1|\cdots|\beta_{m_0})$ has rank $m_0$.

Then for some choice of mass-action rate constants the network $\mathcal{R}'$ has at least $r$ distinct nondegenerate positive equilibria in a single positive stoichiometric compatibility class. In particular, if $\mathcal{R}$ admits multiple positive nondegenerate equilibria, so does every network obtained from it by a finite sequence of these operations.

## Context

Deciding multistationarity directly for large biochemical networks is hard; inheritance results reduce the question to small embedded subnetworks and organize networks into a partial order along which nondegenerate multistationarity propagates upward. The source also treats further enlargements, such as adding linearly independent reactions involving new species, under additional nondegeneracy conditions.

## Depends on

None.

## Proof depends on

None.

## Expansion

All three cases are perturbation arguments around the given nondegenerate equilibria. For (E1) the new reaction gets a small rate constant; the stoichiometric subspace is unchanged, so the implicit function theorem on coordinates of $S$ continues each nondegenerate equilibrium within the same class. For (E2) the inflow and outflow rate constants are both set to $1/\varepsilon$; then $Y=1+O(\varepsilon)$ at equilibrium, the class becomes $(x_0+S)\times\mathbb{R}_{>0}$, and the Jacobian on $S\times\mathbb{R}$ is a small perturbation of a block-triangular matrix with blocks $J(p)|_S$ and $-1/\varepsilon$. For (E3) the second step of each chain is made fast so that the intermediates are slaved to the reactants, and the rank condition on $\beta$ guarantees that the new conservation laws match equilibria of $\mathcal{R}$ to equilibria of $\mathcal{R}'$ in one class. Required sub-lemmas: the implicit function theorem restricted to an affine class, the parametrized persistence of nondegenerate equilibria under regular and singular scalings, and a linear-algebra lemma comparing the stoichiometric subspaces of $\mathcal{R}$ and $\mathcal{R}'$.

## Sources

- M. Banaji and C. Pantea, The inheritance of nondegenerate multistationarity in chemical reaction networks, SIAM J. Appl. Math. 78 (2018) 1105–1130, [doi:10.1137/16m1103506](https://doi.org/10.1137/16m1103506)
