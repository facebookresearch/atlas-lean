# Eventual zero counts for the cosine Taylor polynomials

For each nonnegative integer $d$ and $z\in\mathbb C$, put

$$P_d(z)=\sum_{n=0}^{d}\frac{(-1)^n}{(2n)!}z^{2n}.$$

For each positive integer $k$ there exists an integer $N$ such that, for every $d\ge N$, the polynomial $P_d$ has exactly $2k$ zeros in the open disc $|z|<\pi k$, counted with multiplicity.

## Depends on

- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the truncation index is $d$; the last exponent is $2d$.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): the count concerns the open disc centered at zero in the complex plane.
- [Multiplicity of a root of $f = w$](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): a zero of order $m$ contributes $m$ to the count.

## Proof depends on

- [Zeros of the complex cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-cosine.md): the open disc contains the simple zeros indexed by $-k,\dots,k-1$ and its boundary contains none.
- [Hurwitz’s theorem on zeros in a disc](../../normal-families/hurwitz-zero-count.md): compares the cosine Taylor polynomials with cosine on the disc of radius $\pi k$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): absolute bounds on every closed disc give uniform convergence on compact sets.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=142), v1.10 (November 5, 2026), §5.4.3, Example 5.4.7 and Theorem 5.4.6 with proof, printed p. 142.
- Pinned Mathlib: [power series for complex cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L69-L73), [all its complex zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L33-L41), [derivative of cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L95-L97) and [the sine–cosine square identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L466-L469).
- Pinned Mathlib also gives [the ratio test](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L838-L840), [analyticity of complex cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L111-L112), and [order one at an analytic zero with nonzero derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L363-L369). These are proof inputs, not an implementation of this example.
