# A differentially private mechanism guesses few secret bits

Let $n \ge 0$, and let $G$ assign to each database $d \in \{0,1\}^n$ a probability distribution $G(d)$ on guesses in $\{0,1\}^n$ that is [$(\varepsilon, \delta)$-differentially private](../approximate-differential-privacy/is-approx-dp.md) for [replace-one adjacency](../differential-privacy/replace-one.md), that is, for databases that differ in at most one coordinate. Draw $d$ uniformly from $\{0,1\}^n$ and then a guess $y$ from $G(d)$. Then the [expected number of coordinates on which $y$ agrees with $d$](expected-bit-agreement.md) is at most

$$
\frac{e^\varepsilon}{1 + e^\varepsilon}\, n + \frac{\delta}{1 + e^\varepsilon}\, n = \frac{n\,(e^\varepsilon + \delta)}{1 + e^\varepsilon}.
$$

The coordinates of the guess need not be independent.

## Related topics

- [Le expected Hamming Dist](le-expected-hamming-dist.md): under the same hypotheses, the guess is wrong on at least $n(1 - \delta)/(1 + e^\varepsilon)$ coordinates in expectation.
- [Not is Approx DP of lt expected Bit Agreement bind](not-is-approx-dp-of-lt-expected-bit-agre.md): a discrete mechanism one of whose randomized post-processings agrees with a uniform input on more than $n(e^\varepsilon + \delta)/(1 + e^\varepsilon)$ coordinates in expectation is not $(\varepsilon, \delta)$-differentially private.

## Sources

- Cynthia Dwork and Aaron Roth, "The Algorithmic Foundations of Differential Privacy", Foundations and Trends in Theoretical Computer Science, 2014: Section 2.3, Definition 2.4 (pp. 17–18, $(\varepsilon, \delta)$-differential privacy) and Proposition 2.1 (p. 19, post-processing). The bound on the expected number of agreements is deduced from these; the book does not state it.
