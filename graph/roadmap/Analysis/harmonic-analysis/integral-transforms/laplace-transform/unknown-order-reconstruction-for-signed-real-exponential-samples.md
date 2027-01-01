# Unknown order reconstruction for signed real exponential samples

Let $k\ge 0$ be an integer, $d_0\in\mathbb R$ and $h>0$. Suppose the $2k$ samples are

$$
s_m=\sum_{i=1}^r a_i e^{-T_i(d_0+mh)}\qquad(0\le m < 2k),
$$

where the unknown integer $r$ satisfies $0\le r\le k$, the rates $T_i$ are distinct real numbers, and the amplitudes $a_i$ are nonzero real numbers of either sign. For $0\le j\le k$ let $H_j=(s_{p+q})_{0\le p,q < j}$, with $\det H_0=1$.

The order and the unordered pairs $(T_i,a_i)$ are determined by the samples. The order is

$$
r=\max\{j:0\le j\le k,\ \det H_j\ne 0\}.
$$

The real symmetric matrix $H_k$ has as many positive eigenvalues as there are positive amplitudes, as many negative eigenvalues as there are negative amplitudes, and $k-r$ zero eigenvalues, all counted with multiplicity.

If $r=0$, the reconstruction returns the empty sum. This includes $k=0$. Otherwise let $c=(c_0,\ldots,c_{r-1})^{\mathsf T}$ be the unique solution of

$$
H_r c=-(s_r,\ldots,s_{2r-1})^{\mathsf T}.
$$

The monic polynomial $X^r+\sum_{j=0}^{r-1}c_j X^j$ has $r$ simple positive roots $\beta_1,\ldots,\beta_r$. In any order of the roots, solve the nonsingular system

$$
\sum_{i=1}^r b_i\beta_i^m=s_m\qquad(0\le m < r).
$$

The recovered pairs in that order are

$$
T_i=-\frac{\log\beta_i}{h},\qquad a_i=b_i e^{d_0T_i}.
$$

## Depends on

- [Hankel matrix from the samples](../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/hankel-sparse-recovery/hankel.md)
- [Monic prediction polynomial](../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/hankel-sparse-recovery/annihilator.md)

## Proof depends on

- [Nonsingularity and the exact annihilator](../../../../InformationTheory/error-correcting-codes/polynomial-codes-and-finite-field-roots/hankel-sparse-recovery/hankel-prediction.md), applied to the first $2r$ samples.
- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)
- [Sylvester's law of inertia](../../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Sources

The unknown-order reconstruction and the inertia statement are derived here.

- G. de Prony, *Essai expérimental et analytique*, Journal de l'École Polytechnique 1 (1795), second cahier (Floréal and Prairial, year III), from p. 24, first part, on interpolation (not read; unverified), for the recovery of a sum of exponentials from equally spaced values.
