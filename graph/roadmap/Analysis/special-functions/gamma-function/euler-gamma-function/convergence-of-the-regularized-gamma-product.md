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

## Proof depends on

- [First-order Taylor remainder bound for the exponential](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-sub-one-sub-id-le.md): controls the remainder after the linear term in the exponential factor.
- [Summability of the Basel series](../digamma-and-trigamma-functions/summable-one-div-add-nat-succ-sq.md): bounds the sum of the quadratic errors on a fixed disc.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): applied to the absolute deviations of the tail factors from one.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): compact convergence of the holomorphic partial products gives holomorphy of the limit.

## Expansion

Attach the nonvanishing infinite-product criterion of §14, Lemmas 8–9 (pp. 43–44), applied after removing the finitely many factors that vanish on the disc under consideration.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=46), MAT 205A, revision of May 14, 2020, §14, proof of the infinite-product representation, printed pp. 43–44, especially the disk-by-disk separation of the finite factors after Lemma 9 on p. 44.
