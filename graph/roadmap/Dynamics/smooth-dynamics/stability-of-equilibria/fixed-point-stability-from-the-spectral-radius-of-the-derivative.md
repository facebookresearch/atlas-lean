# Stability of a fixed point from the spectral radius of the derivative

Let $V\subseteq\mathbb R^N$ be open, let $G:V\to\mathbb R^N$, and let $p\in V$ satisfy $G(p)=p$. Suppose that $G$ is differentiable at $p$ with derivative $M\in\mathbb R^{N\times N}$; nothing is assumed about $G$ at other points. Let $|\cdot|$ be a norm on $\mathbb R^N$.

1. If every complex eigenvalue of $M$ has modulus less than $1$, then there are $C\ge1$, $q\in(0,1)$ and $\delta>0$ such that for every $x$ with $|x-p|<\delta$ all iterates $G^n(x)$ are defined and

    $$
    |G^n(x)-p|\le C\,q^n\,|x-p|\qquad(n\ge0).
    $$

2. If some complex eigenvalue of $M$ has modulus greater than $1$, then there is $\varepsilon>0$ such that every neighbourhood of $p$ contains a point $x$ for which some iterate $G^n(x)$ is defined and satisfies $|G^n(x)-p|\ge\varepsilon$. So $p$ is not stable. The other eigenvalues of $M$ may have any modulus, $1$ included.

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Complex eigenvalues of a real linear map](../stable-manifold-theorem/complex-eigenvalues.md)

## Proof depends on

- [Exponential stability of linear difference equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-difference-equations.md), for the bound of the powers of a matrix by the moduli of its eigenvalues
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), for the decomposition of $\mathbb R^N$ in item 2
- The kernel of a product of two coprime polynomials in $M$ is the direct sum of the two kernels (`Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime` and `Polynomial.disjoint_ker_aeval_of_isCoprime` in Mathlib)
- Any two norms on $\mathbb R^N$ are equivalent (`LinearMap.continuous_of_finiteDimensional` in Mathlib)

## Expansion

Compare item 1 with the fixed-point test in Theorem 10.1 of the cited book, and look for a published form of item 2 that allows eigenvalues of modulus $1$.

## Related results

- [A local contraction towards a point gives local asymptotic stability](is-locally-asymptotically-stable-on-of-d.md)
- [Escaping orbits make a point unstable](not-is-lyapunov-stable-on-of-escape.md)
- [Derivative test for a fixed point of a real function](is-locally-asymptotically-stable-on-of-h.md), the case $N=1$

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, Theorem 10.1: background, for the fixed-point test by the derivative.
- The two items in this form and their proofs are derived here.
