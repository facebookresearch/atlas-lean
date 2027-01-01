# Eigenvalues and min–max for a closed form with compactly embedded domain

Let $H$ be an infinite-dimensional real or complex Hilbert space, with an inner product that is linear in the second argument and conjugate linear in the first one. Let $V\subseteq H$ be a dense linear subspace, and let $s$ be a symmetric (in the complex case Hermitian) form on $V$, linear in the second argument and conjugate linear in the first one, with $s(f,f)\ge0$ for all $f\in V$. Suppose that $V$ is complete in the norm $\|f\|_s=\bigl(s(f,f)+\|f\|_H^2\bigr)^{1/2}$ and that every sequence bounded in this norm has a subsequence that converges in $H$. Let $A$ be the operator with the domain of all $f\in V$ for which some $v\in H$ satisfies $s(f,g)=\langle v,g\rangle_H$ for all $g\in V$, and put $Af=v$. Then $A+I$ is a bijection from the domain of $A$ onto $H$, its inverse is a compact operator on $H$, and:

1. There are an orthonormal basis $e_1,e_2,\dots$ of $H$ and real numbers $0\le\lambda_1\le\lambda_2\le\cdots$ with $\lambda_k\to\infty$ such that $e_k$ lies in the domain of $A$ and $Ae_k=\lambda_ke_k$. Every eigenvalue of $A$ occurs in this sequence, as often as its multiplicity says.
2. For all $f\in V$ one has $s(f,f)=\sum_k\lambda_k|\langle f,e_k\rangle_H|^2$.
3. For every $k\ge1$,

$$
\lambda_k=\min_{\substack{F\subseteq V\\\dim F=k}}\ \max_{0\ne f\in F}\frac{s(f,f)}{\|f\|_H^2},
$$

where $F$ runs over linear subspaces, and the minimum is attained at the span of $e_1,\dots,e_k$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Maximum principle as a sequence in infinite dimension](../../spectral-theorem-for-compact-self-adjoint-operat/exists-ordered-eigenvalue-sequence.md), for a compact self-adjoint operator on $H$
- [Parseval’s identity for a Hilbert basis](../../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), for item 2, in $H$ and in $V$

## Related results

- [Operator representing a closed semibounded form](operator-representing-a-closed-semibounded-form.md), for the self-adjointness of $A$ in the complex separable case, without compactness

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
