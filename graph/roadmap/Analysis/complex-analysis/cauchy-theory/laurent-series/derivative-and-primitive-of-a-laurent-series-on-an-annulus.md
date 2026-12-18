# The derivative and a primitive of a Laurent series on an annulus

Fix $p\in\mathbb C$ and $0\le r_1<r_2\le\infty$. On $A=\{z:r_1<|z-p|<r_2\}$, suppose $f(z)=\sum_{n\in\mathbb Z}c_n(z-p)^n$ with complex coefficients and uniform convergence on each compact subset of $A$. The negative and nonnegative tails are summed separately, not by symmetric truncation.

Then $f$ is holomorphic on $A$, and its derivative is given by

$$f'(z)=\sum_{n\in\mathbb Z}n c_n(z-p)^{n-1}.$$

If $c_{-1}=0$, a holomorphic primitive of $f$ on the entire set $A$ is

$$F(z)=\sum_{n\in\mathbb Z\setminus\{-1\}}\frac{c_n}{n+1}(z-p)^{n+1},\qquad F'=f.$$

Both displayed series converge uniformly on every compact subset of $A$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative is over the complex scalars; a primitive is a function with that derivative equal to $f$.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact subsets are taken inside the open region between the two radii.
- [Convergence of a series in order](../../../sequences-and-series/convergence/numerical-series/riemann-rearrangement-theorem/ordered-has-sum.md): apply the real partial-sum definition to real and imaginary parts of each tail separately, in the orders $n=0,1,\ldots$ and $n=-1,-2,\ldots$. Symmetric truncation is not the hypothesis.

## Proof depends on

- [Locally uniform limits of holomorphic functions are holomorphic](../locally-uniform-limit-of-holomorphic.md): on the punctured region all finite Laurent sums are holomorphic.
- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): apply termwise differentiation to the two tails separately. For the integrated series the integer-power rule gives back every term of $f$ except the omitted one, which is zero by hypothesis.
- [Derivative series of a locally normally convergent holomorphic series](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/deriv.md): local normal convergence also passes to the two derivative tails, giving convergence on compact subsets.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): independent verification of the exercise. Enclose a nonempty compact subset in $s\le |z-p|\le t$ and choose finite radii $r_1<a<s\le t<b<r_2$. The terms of the separate convergent tails at $p+b$ and $p+a$ are bounded, say $|c_n|b^n\le M$ for $n\ge0$ and $|c_{-k}|a^{-k}\le N$ for $k\ge1$. On the closed subannulus the two tails are thus bounded term by term by $M(t/b)^n$ and $N(a/s)^k$. These summable bounds also work for the primitive after multiplication by $t$, since $|n+1|\ge1$ for every retained index.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): apply the geometric bounds to the primitive tails on each closed subannulus. For the derivative tails, local normal convergence gives uniform convergence on each compact subset by a finite cover.

## Related topics

- [Laurent expansion on an annulus](../laurent-expansion.md): existence of coefficients for a given holomorphic function is different from calculus on a given series.
- [The reciprocal function has no antiderivative on an annulus](../contour-integrals-and-antiderivatives/not-exists-has-deriv-at-inv-on-annulus.md): the reciprocal term on an annulus need not have a single-valued primitive.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=107), v1.10 (November 5, 2026), §4.4, Proposition 4.4.3(i)–(ii), printed pp. 107–108. The region is defined on pp. 103–104; the two independent limits are specified on p. 104. The proof is posed as an exercise in [Exercise 4.4.1, p. 108](https://www.jirka.org/ca/ca.pdf#page=108), with a hint to §3.4.2, [Theorem 3.4.5, p. 84](https://www.jirka.org/ca/ca.pdf#page=84).
- Pinned Mathlib: [derivative of an integer power away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/ZPow.lean#L62-L64).
