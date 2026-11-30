# Irrationality of $\zeta(5)$

The real number

$$
\zeta(5)=\sum_{n=1}^{\infty}\frac{1}{n^5}
$$

is irrational: for all integers $p$ and $q$ with $q>0$, one has $\zeta(5)\ne p/q$.

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)

## Proof depends on

The Hankel-determinant construction and arithmetic and analytic estimates below are the prerequisites to separate in an expansion.

## Expansion

Follow Fauzan's 2026 argument and the external Lean development cited below. Separate the rational-function moment functional, its Hankel determinant, the integral normalization and prime-adic denominator estimates, determinant positivity/nonvanishing, and the asymptotic upper bound. Under the hypothesis that $\zeta(5)$ is rational, these give a positive integer smaller than one for sufficiently large parameters. Certify the numerical inequalities used in the upper bound.

For a Lean implementation, compare the existing external proof with ATLAS's pinned dependencies before porting it. Its public endpoint is `Irrational (riemannZeta 5).re`, with companion checks identifying Mathlib's zeta function with the series and proving its imaginary part is zero. The external development is a source to reuse, not an ATLAS declaration credited by this page.

## Sources

- A. Fauzan, [*$\zeta(5)$ is irrational*](https://doi.org/10.5281/zenodo.22826419), preprint, 17 September 2026. The attribution and Hankel-determinant method are also described in Section 1 of Fischler–Lai–Sprang–Zudilin below.
- External Lean source, [`zeta5_is_irrational`](https://github.com/domino14/zeta5/blob/3da8eb1b91f9a90a1c0b7959e845c060dbd16256/Zeta5/Claim.lean#L15-L29), at revision `3da8eb1b91f9a90a1c0b7959e845c060dbd16256`; the statement and its axiom-check command are shown there.
- S. Fischler, L. Lai, J. Sprang and W. Zudilin, [*Many more odd zeta values are irrational*](https://arxiv.org/html/2611.16156v1), preprint, 12 November 2026, Section 1 and reference [7].
