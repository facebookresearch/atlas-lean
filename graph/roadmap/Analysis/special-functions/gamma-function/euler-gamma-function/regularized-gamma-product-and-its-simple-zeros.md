# Convergence of the regularized gamma product

For $s\in\mathbb C$ and positive integers $N$, set

$$
P_N(s)=\prod_{n=1}^{N}\left(1+\frac{s}{n}\right)e^{-s/n}.
$$

The series $\sum_{n\ge1}|(1+s/n)e^{-s/n}-1|$ converges uniformly on each compact subset of $\mathbb C$, and the partial products converge there uniformly to an entire function $P$. Its zeros are precisely $-1,-2,-3,\ldots$, each simple: $P(-n)=0$ and $P'(-n)\ne0$ for every integer $n\ge1$.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): uniform convergence is asserted on every compact set.
- [Entire functions](../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md): the product limit is holomorphic throughout the complex plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the complex derivative of the limit is nonzero at each of its listed zeros.
- [Uniform convergence as convergence of the supremum errors](../../../sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/tendsto-uniformly-on-iff-tendsto-sup-nor.md)

## Proof depends on

- [First-order Taylor remainder bound for the exponential](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-sub-one-sub-id-le.md): controls the remainder after the linear term in the exponential factor.
- [Summability of the Basel series](../digamma-and-trigamma-functions/summable-one-div-add-nat-succ-sq.md): bounds the sum of the quadratic errors on a fixed disc.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): applied to the absolute deviations of the tail factors from one.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): compact convergence of the holomorphic partial products gives holomorphy of the limit.
- [The complex exponential is holomorphic and equal to its own derivative](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): holomorphy of the exponential given by its power series.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): bound each compact set by a disc.
- [Addition law for the complex exponential](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): combine opposite exponents in the remainder identity.
- [Value of the complex exponential at zero](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md): the product of the two opposite exponentials is one.
- [Modulus of the complex exponential](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): bound the compensating exponential on that disc.
- [The linear part is the derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): the affine factors and the exponent arguments.
- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): holomorphy of the exponential factors.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): differentiate the finite products and isolate the simple linear zero.
- [A summable majorant for the deviations of factors](../../../sequences-and-series/convergence/uniform-convergence/local-uniform-convergence-of-products-near-one/a-summable-majorant-for-the-deviations-of-factor.md): local uniform convergence on bounded open discs, also for the tail.
- [Nonvanishing of a product with summable deviations from one](../../../sequences-and-series/convergence/convergence-tests/nonzero-product-from-summable-deviations.md): the tail after the finitely many possible zero factors has nonzero limit at each point of the disc.

## Sources

- Dan Romik, *Complex Analysis Lecture Notes*, MAT 205A, revision of May 14, 2020, §14, proof of the infinite-product representation, printed pp. 43–44 (not read; unverified). Lemmas 8 and 9 give the nonvanishing and compact convergence criteria. The calculation and disc argument after Lemma 9 on p. 44 treat the absolute deviations, the entire limit and the simple zeros of this product.
