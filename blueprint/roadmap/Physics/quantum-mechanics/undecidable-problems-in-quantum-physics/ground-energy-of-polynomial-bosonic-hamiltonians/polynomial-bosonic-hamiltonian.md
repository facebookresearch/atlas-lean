# Polynomial bosonic Hamiltonian

This page sets out which operators on finitely many bosonic modes are called polynomial bosonic Hamiltonians, how they are written, and which coefficients they may have.

**Modes and operators.** For $n$ bosonic modes, let $\mathcal H=L^2(\mathbb R^n)$ and let $\mathcal S\subset\mathcal H$ be the Schwartz space of smooth functions that, with all their derivatives, decay faster than every power of the coordinates. It is a dense subspace on which the position operators $X_1,\dots,X_n$ (multiplication by the coordinates) and the momentum operators $P_1,\dots,P_n$ ($-i$ times the partial derivatives) act and satisfy $[X_j,P_k]=i\delta_{jk}$, where $\delta_{jk}$ is $1$ if $j=k$ and $0$ otherwise. The number operators are $N_j=(X_j^2+P_j^2-1)/2$. Write $\mathbb Z_+=\{0,1,2,\dots\}$; for multi-indices $\boldsymbol\mu,\boldsymbol\nu\in\mathbb Z_+^n$ write $X^{\boldsymbol\mu}=X_1^{\mu_1}\cdots X_n^{\mu_n}$, $P^{\boldsymbol\nu}=P_1^{\nu_1}\cdots P_n^{\nu_n}$ and $|\boldsymbol\mu|=\mu_1+\cdots+\mu_n$, with $\boldsymbol\mu+\boldsymbol\nu$ the sum taken entry by entry. Write $\mathbb Q(i)$ for the set of numbers $r+si$ with $r$ and $s$ rational.

**Definition.** A polynomial bosonic Hamiltonian is an essentially self-adjoint polynomial in the position and momentum operators of finitely many modes. Precisely, a *polynomial bosonic Hamiltonian of degree $d$* on $n$ modes is an operator on $\mathcal S$ given in the normal form
$$
H=\sum_{\substack{\boldsymbol\mu,\boldsymbol\nu\in\mathbb Z_+^n\\ |\boldsymbol\mu+\boldsymbol\nu|\le d}}h_{\boldsymbol\mu,\boldsymbol\nu}X^{\boldsymbol\mu}P^{\boldsymbol\nu}
$$
with constant coefficients $h_{\boldsymbol\mu,\boldsymbol\nu}\in\mathbb Q(i)$ such that $H$ is symmetric and essentially self-adjoint on $\mathcal S$; the energy of $H$ is that of its self-adjoint closure.

The ordered monomials $X^{\boldsymbol\mu}P^{\boldsymbol\nu}$ are linearly independent, so the coefficients and the degree are determined by the operator. Degree $2$ gives the Gaussian Hamiltonians. Such operators are in general unbounded, and their spectrum need not be bounded below.

The coefficients are taken in $\mathbb Q(i)$, and self-adjointness is part of the definition, because a symmetric operator written in this normal form can need non-real coefficients, as for $N_1^2$, whose expansion contains the term $-iX_1P_1$, and the operator $X_1P_1$, which has a rational coefficient, is not symmetric, since its expectation in every normalized state has imaginary part $1/2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, "Bosonic quantum computational complexity", *Quantum* 10, 2110, 2026, doi:[10.22331/q-2026-05-20-2110](https://doi.org/10.22331/q-2026-05-20-2110); read in arXiv:2410.04274v3 ([arXiv](https://arxiv.org/abs/2410.04274v3)), whose numbering is used: end of Section 2.3.4.
