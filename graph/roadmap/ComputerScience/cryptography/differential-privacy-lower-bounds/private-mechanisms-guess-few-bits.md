# A differentially private mechanism guesses few secret bits

Let $n \ge 0$, and let $G$ assign to each database $d \in \{0,1\}^n$ a probability distribution $G(d)$ on guesses in $\{0,1\}^n$ that is [$(\varepsilon, \delta)$-differentially private](../approximate-differential-privacy/is-approx-dp.md) for [replace-one adjacency](../differential-privacy/replace-one.md), that is, for databases that differ in at most one coordinate. Draw $d$ uniformly from $\{0,1\}^n$ and then a guess $y$ from $G(d)$. Then the [expected number of coordinates on which $y$ agrees with $d$](expected-bit-agreement.md) is at most

$$
\frac{e^\varepsilon}{1 + e^\varepsilon}\, n + \frac{\delta}{1 + e^\varepsilon}\, n = \frac{n\,(e^\varepsilon + \delta)}{1 + e^\varepsilon}.
$$

The coordinates of the guess need not be independent.

## Remarks

The source's claims beyond the statement above. Equivalently, the guess is wrong on at least $n(1 - \delta)/(1 + e^\varepsilon)$ coordinates in expectation, almost half of them when $\varepsilon$ and $\delta$ are small ([Le expected Hamming Dist](le-expected-hamming-dist.md)); so a discrete mechanism whose output lets a randomized post-processing recover more coordinates than the bound in expectation is not $(\varepsilon, \delta)$-differentially private ([Not is Approx DP of lt expected Bit Agreement bind](not-is-approx-dp-of-lt-expected-bit-agre.md)).

## Sources

- Cynthia Dwork and Aaron Roth, "The Algorithmic Foundations of Differential Privacy", Foundations and Trends in Theoretical Computer Science, 2014.
