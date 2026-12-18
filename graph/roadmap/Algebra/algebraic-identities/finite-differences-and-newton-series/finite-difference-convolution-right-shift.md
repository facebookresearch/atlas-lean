# Right translation of a finite-difference convolution

Fix a real step $b>0$ and a nonnegative integer $n$. Let $p,r\in\mathbb R[x]$ each be zero or have degree at most $n$, and put $(S_b f)(x)=f(x-b)$ for any polynomial $f$. For the unscaled finite-difference convolution $C_{b,n}$, translating the first input translates the output by the same step:

$$
C_{b,n}(S_b p,r)=S_b\bigl(C_{b,n}(p,r)\bigr).
$$

The second input is unchanged.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Unscaled finite-difference convolution](unscaled-finite-difference-convolution.md)

## Proof depends on

- [Scaled backward difference of a polynomial](scaled-backward-difference.md)

## Sources

- Jonathan Leake and Nick Ryder, *Connecting the $q$-multiplicative convolution and the finite difference convolution*, Advances in Mathematics 374 (2020), article 107334, doi:10.1016/j.aim.2020.107334; arXiv:1712.02499v1, proofs of Lemma 3.11, p. 18, and Corollary 1.4, p. 19.
