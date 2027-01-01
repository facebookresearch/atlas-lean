# The least uniform exponential base for stable matching counts

Let $f(n)$ be the maximum number of stable bijections over two-sided markets with $n$ agents per side and complete strict preferences. There is a finite real number $L$ satisfying

$$
\lim_{n\to\infty} f(n)^{1/n}=L=\sup_{k\ge1}f(k)^{1/k}
=\min\{c\ge1:\ \forall n\ge1,\ f(n)\le c^n\}.
$$

For each fixed $k\ge1$ one has $f(n)\ge f(k)^{\lfloor n/k\rfloor}$ for all $n\ge1$. In particular $L\ge 3^{1/3}$ from the market with three agents per side. These statements leave the value of $L$ and the behavior of $f(n)/L^n$ undetermined.

## Depends on

- [Stable matching](../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)
- [Max Stable Matching Count](../../../Combinatorics/elementary-enumeration/counting-stable-matchings/max-stable-matching-count.md)

## Proof depends on

- [Stable bijections of two balanced blocks](stable-bijections-of-two-balanced-blocks.md)
- [An exponential upper bound for the maximum number of stable matchings](exponential-upper-bound/exponential-bound-for-the-maximum-count.md)
- [The block bound is not sharp for three agents per side](../../../Combinatorics/elementary-enumeration/counting-stable-matchings/two-pow-half-lt-max-stable-matching-coun.md)
- [The normalised limit of a subadditive sequence](../../../Analysis/sequences-and-series/convergence/real-sequences-and-subsequences/fekete-s-subadditive-lemma/the-normalised-limit-of-a-subadditive-sequence.md)
- Monotonicity and continuity of the exponential function and the product rule for the logarithm.

## Expansion

Check the source for the uniform upper bound. Apply the subadditive limit theorem to the negative logarithm, with value zero at index zero. Distinguish attainment of the least uniform base from attainment of the supremum by a finite market.

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, *A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*, arXiv:1711.01032v2, for the extremal question.
