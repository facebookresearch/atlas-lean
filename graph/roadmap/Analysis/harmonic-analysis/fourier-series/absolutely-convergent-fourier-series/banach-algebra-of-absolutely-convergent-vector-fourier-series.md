# The Banach algebra of absolutely convergent Fourier series with coefficients in a Banach algebra

Let $\mathcal A$ be a complex Banach algebra with unit $1$, not necessarily commutative, and $n\ge1$. Let $W(\mathcal A)$ be the set of families $a=(a_k)_{k\in\mathbb Z^n}$ in $\mathcal A$ with $\|a\|_W=\sum_k\|a_k\|<\infty$, with the product $(a*b)_k=\sum_{j\in\mathbb Z^n}a_jb_{k-j}$, and for $a\in W(\mathcal A)$ let $F_a(t)=\sum_ka_ke^{2\pi i\langle k,t\rangle}$ on $\mathbb T^n=\mathbb R^n/\mathbb Z^n$. Then:

1. $W(\mathcal A)$ is a Banach algebra with the unit $\delta_0\cdot1$ and $\|a*b\|_W\le\|a\|_W\|b\|_W$.
2. $a\mapsto F_a$ is an injective unital algebra homomorphism into the continuous functions $\mathbb T^n\to\mathcal A$, with $\sup_t\|F_a(t)\|\le\|a\|_W$ and $a_k=\int_{[0,1]^n}F_a(t)e^{-2\pi i\langle k,t\rangle}\,dt$.
3. Every smooth $\varphi\colon\mathbb T^n\to\mathbb C$ has absolutely summable Fourier coefficients $\hat\varphi_k$, and $\hat\varphi\cdot1=(\hat\varphi_k1)_k$ lies in the centre of $W(\mathcal A)$, with $F_{\hat\varphi\cdot1}=\varphi\cdot1$.

So $W(\mathcal A)$ may be identified with the algebra of the functions $F_a$, and the smooth scalar functions on the torus are central elements of it.

## Depends on

- [Wiener algebra on the circle](in-wiener-algebra.md), the scalar case for $n=1$

## Proof depends on

- [$L^p$ is complete for $1\le p\le\infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md), with $p=1$ and the counting measure on $\mathbb Z^n$, for the completeness of $W(\mathcal A)$
- For absolutely summable families in a Banach algebra the products over all pairs of indices are absolutely summable, and their sum is the product of the sums (`summable_mul_of_summable_norm` and `tsum_mul_tsum_of_summable_norm` in Mathlib); the pairs $(j,l)$ are then grouped by $j+l$ (`Summable.tsum_sigma'` in Mathlib), with the factors in their original order
- Integration by parts on an interval (`intervalIntegral.integral_mul_deriv_eq_deriv_mul` in Mathlib) and [the $p$-series](../../../sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md) with $p=2$, for item 3
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), for the uniqueness of Fourier coefficients of continuous functions

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- S. Bochner and R. S. Phillips, *Absolutely convergent Fourier expansions for non-commutative normed rings*, Ann. of Math. (2) 43 (1942), 409–418, for the setting, as background.
- The statement in this form and its proof are derived here.
