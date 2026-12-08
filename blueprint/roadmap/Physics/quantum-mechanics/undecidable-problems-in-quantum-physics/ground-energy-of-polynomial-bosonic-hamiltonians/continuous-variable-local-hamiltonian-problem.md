# Continuous-variable local Hamiltonian problem

This page concerns deciding, for a polynomial bosonic Hamiltonian on finitely many modes, how low its energy goes over a chosen set of states, posed as a promise problem with two thresholds.

**Setting.** For $n$ bosonic modes, let $\mathcal H=L^2(\mathbb R^n)$ and let $\mathcal S\subset\mathcal H$ be the Schwartz space, a dense subspace on which the position operators $X_1,\dots,X_n$ (multiplication by the coordinates) and the momentum operators $P_1,\dots,P_n$ ($-i$ times the partial derivatives) act. Write $\mathbb Z_+=\{0,1,2,\dots\}$; for multi-indices $\boldsymbol\mu,\boldsymbol\nu\in\mathbb Z_+^n$ write $X^{\boldsymbol\mu}=X_1^{\mu_1}\cdots X_n^{\mu_n}$, $P^{\boldsymbol\nu}=P_1^{\nu_1}\cdots P_n^{\nu_n}$ and $|\boldsymbol\mu|=\mu_1+\cdots+\mu_n$, with $\boldsymbol\mu+\boldsymbol\nu$ the sum taken entry by entry. A degree-$d$ Hamiltonian $H$ on $n$ modes with rational coefficients is a polynomial bosonic Hamiltonian of degree $d$ whose normal-form coefficients are all rational numbers, that is, an operator on $\mathcal S$ in the normal form
$$
H=\sum_{\substack{\boldsymbol\mu,\boldsymbol\nu\in\mathbb Z_+^n\\ |\boldsymbol\mu+\boldsymbol\nu|\le d}}h_{\boldsymbol\mu,\boldsymbol\nu}X^{\boldsymbol\mu}P^{\boldsymbol\nu}
$$
with constant coefficients $h_{\boldsymbol\mu,\boldsymbol\nu}\in\mathbb Q$, such that $H$ is symmetric and essentially self-adjoint on $\mathcal S$. For a normalized state $\psi\in\mathcal S$, $\langle\psi|H|\psi\rangle$ is the inner product of $\psi$ with $H\psi$, the energy of $H$ in $\psi$.

**Definition.** Let $\mathcal T$ be a set of normalized states in $\mathcal S$, and fix a constant $C>0$ and a positive polynomial $p$. For a polynomial bosonic Hamiltonian $H$, its ground-energy problem asks whether the lowest energy is below one threshold or above another; precisely, an instance of $\mathsf{CVLH}^d_{\mathcal T}(a,b)$ with these bounds is a degree-$d$ Hamiltonian $H$ on $n$ modes with rational coefficients satisfying $|h_{\boldsymbol\mu,\boldsymbol\nu}|\le C$, together with rational thresholds $a<b$ with $b-a\ge1/p(n)$, all given as input, under the promise that either $\inf_{\psi\in\mathcal T}\langle\psi|H|\psi\rangle\le a$ or $\inf_{\psi\in\mathcal T}\langle\psi|H|\psi\rangle\ge b$; the yes instances are those of the first kind.

The constant $C$ and the polynomial $p$ are fixed before the inputs, so that they restrict which inputs are instances: $C$ bounds the coefficients by a constant, and $p$ keeps the thresholds apart by at least the inverse of a polynomial in $n$.

When $\mathcal T$ is the set of all normalized states in $\mathcal S$, written $\mathcal T=\mathcal H$, the infimum is the bottom of the spectrum of the closure of $H$, since $\mathcal S$ is a core for it, that is, the closure of $H$ restricted to $\mathcal S$ is the whole closure.

## Depends on

- [Polynomial-time reduction between promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/promise-reduces.md)
- [Polynomial bosonic Hamiltonian](polynomial-bosonic-hamiltonian.md)

## Proof depends on

None.

## Sources

- U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, "Bosonic quantum computational complexity", *Quantum* 10, 2110, 2026, doi:[10.22331/q-2026-05-20-2110](https://doi.org/10.22331/q-2026-05-20-2110); read in arXiv:2410.04274v3 ([arXiv](https://arxiv.org/abs/2410.04274v3)), whose numbering is used: Definition 5.2.
