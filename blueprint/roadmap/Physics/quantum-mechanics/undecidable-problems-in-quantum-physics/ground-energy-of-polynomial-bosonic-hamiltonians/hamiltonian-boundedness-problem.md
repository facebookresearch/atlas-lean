# Hamiltonian boundedness problem

This page concerns deciding, for a polynomial bosonic Hamiltonian on finitely many modes given by its coefficients, whether its energy over a chosen set of states can go down without limit.

**Setting.** For $n$ bosonic modes, let $\mathcal H=L^2(\mathbb R^n)$ and let $\mathcal S\subset\mathcal H$ be the Schwartz space, a dense subspace on which the position operators $X_1,\dots,X_n$ (multiplication by the coordinates) and the momentum operators $P_1,\dots,P_n$ ($-i$ times the partial derivatives) act. Write $\mathbb Z_+=\{0,1,2,\dots\}$; for multi-indices $\boldsymbol\mu,\boldsymbol\nu\in\mathbb Z_+^n$ write $X^{\boldsymbol\mu}=X_1^{\mu_1}\cdots X_n^{\mu_n}$, $P^{\boldsymbol\nu}=P_1^{\nu_1}\cdots P_n^{\nu_n}$ and $|\boldsymbol\mu|=\mu_1+\cdots+\mu_n$. A degree-$d$ Hamiltonian $H$ on $n$ modes in normal form is a polynomial bosonic Hamiltonian of degree $d$, that is, an operator on $\mathcal S$ written as $H=\sum_{|\boldsymbol\mu+\boldsymbol\nu|\le d}h_{\boldsymbol\mu,\boldsymbol\nu}X^{\boldsymbol\mu}P^{\boldsymbol\nu}$ with constant coefficients $h_{\boldsymbol\mu,\boldsymbol\nu}$ in $\mathbb Q(i)$ (the numbers $r+si$ with $r,s$ rational), symmetric and essentially self-adjoint on $\mathcal S$. Let $\mathcal T$ be a set of normalized states in $\mathcal S$. For $\psi\in\mathcal T$, $\langle\psi|H|\psi\rangle$ is the inner product of $\psi$ with $H\psi$, the energy of $H$ in $\psi$.

**Definition.** For a polynomial bosonic Hamiltonian $H$, its boundedness problem asks whether the spectrum is bounded below; precisely, $\mathsf{HBound}^d_{\mathcal T}$ asks, given a degree-$d$ Hamiltonian on $n$ modes in normal form with coefficients bounded by a constant $C$ fixed in advance, whether $\inf_{\psi\in\mathcal T}\langle\psi|H|\psi\rangle>-\infty$, that is, whether $H$ is bounded below on $\mathcal T$.

When $\mathcal T$ is the set of all normalized states in $\mathcal S$, written $\mathcal T=\mathcal H$, the infimum is the bottom of the spectrum of the closure of $H$, since $\mathcal S$ is a core for it, that is, the closure of $H$ restricted to $\mathcal S$ is the whole closure.

## Depends on

- [Polynomial bosonic Hamiltonian](polynomial-bosonic-hamiltonian.md)

## Proof depends on

None.

## Sources

- U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, "Bosonic quantum computational complexity", *Quantum* 10, 2110, 2026, doi:[10.22331/q-2026-05-20-2110](https://doi.org/10.22331/q-2026-05-20-2110); read in arXiv:2410.04274v3 ([arXiv](https://arxiv.org/abs/2410.04274v3)), whose numbering is used: Definition 5.3.
