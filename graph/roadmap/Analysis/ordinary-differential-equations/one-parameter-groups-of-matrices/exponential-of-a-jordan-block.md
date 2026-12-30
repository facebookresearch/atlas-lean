# Exponential of a time-scaled Jordan block

Let $K=\mathbb R$ or $\mathbb C$, let $k\ge 1$ be an integer and let $J$ be the $k\times k$ Jordan block over $K$ with $\lambda\in K$ on the diagonal and ones immediately above it. All other entries are zero. For every $t\in\mathbb R$ and $1\le i,j\le k$,

$$
\bigl(\exp(tJ)\bigr)_{ij}=
\begin{cases}
 e^{\lambda t}\dfrac{t^{j-i}}{(j-i)!}, & i\le j,\\
 0, & i>j.
\end{cases}
$$

Here $\exp(tJ)=\sum_{r=0}^{\infty}(tJ)^r/r!$, with $(tJ)^0=I_k$ the identity matrix. The diagonal uses $t^0=1$ even at $t=0$, and $0!=1$.

## Depends on

- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md): here the numbering starts at one.
- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md): the same series defines the real matrix exponential.
- [The recursive factorial function](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the commuting summands are $t\lambda I_k$ and $tN$, where $N=J-\lambda I_k$.
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the scalar factor in $\exp(t\lambda I_k)=e^{\lambda t}I_k$.
- [Powers of a nilpotent Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/powers-of-a-nilpotent-jordan-block.md): the positions of the ones in $N^r$ and the vanishing of $N^k$.
- [Splitting the exponential series](exp-smul-eq-sum-add.md): the cutoff after degree $k-1$ for $\exp(tN)$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=81), author's preliminary version of AMS Graduate Studies in Mathematics 140 (2012), §3.2, (3.42), p. 70; §3.1, Lemma 3.1, p. 61, and the powers of $N$ between (3.18) and (3.19), pp. 62–63.
- Mathlib, [`NormedSpace.algebraMap_exp_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L474 "NormedSpace.algebraMap_exp_comm"), for the exponential of a scalar multiple of the identity.
