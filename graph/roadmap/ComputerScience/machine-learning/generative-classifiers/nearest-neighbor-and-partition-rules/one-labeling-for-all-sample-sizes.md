# One labeling for all sample sizes

Let $(a_n)$ be a nonincreasing sequence of positive numbers tending to zero with $a_1\le 1/16$. Fix any masses $p_1\ge p_2\ge\cdots>0$ summing to one that satisfy the [tail conditions](slow-rate-atom-masses.md): $\sum_{j>n}p_j\ge\max\{8a_n,32n p_{n+1}\}$ for every $n\ge 1$.

Let $X_1,X_2,\ldots$ be independent draws from the positive integers with masses $p_j$. For $r\in[0,1)$ give atom $j$ the label $b_j(r)$, the $j$th binary digit of $r$ after the point, using the terminating expansion at dyadic rationals.

For any sequence of deterministic binary classification rules $g_n$, train on $D_n(r)=((X_i,b_{X_i}(r)))_{i=1}^n$. Write

$$
L_n(r)=\sum_{j\ge 1}p_j\,\mathbf 1\{g_n(j,D_n(r))\ne b_j(r)\}
$$

for the error probability given the sample. Let $R$ be uniform on $[0,1)$ and independent of the whole sequence of draws. With $\mathbb E_X$ denoting expectation over the draws alone and $\mathbb E_{R,X}$ over both sources of randomness,

$$
\sup_{0\le r<1}\inf_{n\ge 1}\frac{\mathbb E_X L_n(r)}{2a_n}
\ge \mathbb E_{R,X}\left[\inf_{n\ge 1}\frac{L_n(R)}{2a_n}\right]
\ge 1-\sum_{n\ge 1}e^{-2n}>\tfrac12.
$$

In particular, there is a single $r$ for which $\mathbb E_X L_n(r)\ge a_n$ for every $n\ge 1$.

## Depends on

- [Atom masses and tail conditions](slow-rate-atom-masses.md)
- [Binary digits of a uniform number](uniform-binary-digits.md)
- [Binary learning rule](../../pac-learning/replicable-private-and-universal-learning/learning-rule.md)
- [Learning curve](../../pac-learning/replicable-private-and-universal-learning/learning-curve.md)

## Proof depends on

- [Classification errors on unseen atoms](unseen-atom-errors.md)
- [Lower tail of a weighted sum of fair bits](weighted-fair-bits-lower-tail.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Integration of a conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Sum of a geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://luc.devroye.org/LucDevroye+LaszloGyorfi+GaborLugosi-AProbabilisticTheoryOfPatternRecognition-10.1007_978-1-4612-0711-5-1996.pdf#page=127), Springer (1996), §7.2, proof of Theorem 7.2, pp. 115–117 (the supremum over labelings and infimum over sample sizes on p. 116 and the simultaneous bound on p. 117).
