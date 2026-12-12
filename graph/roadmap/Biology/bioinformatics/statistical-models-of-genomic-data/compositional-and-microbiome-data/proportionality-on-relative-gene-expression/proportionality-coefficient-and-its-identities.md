# Proportionality coefficient as scaled log-ratio variance

Let $A$ and $B$ be real random variables on a probability space, both square-integrable, with $\operatorname{var}(A) + \operatorname{var}(B) > 0$, and let

$$\rho(A, B) = \frac{\operatorname{var}(A + B) - \operatorname{var}(A - B)}{\operatorname{var}(A + B) + \operatorname{var}(A - B)}$$

be their [proportionality coefficient](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality.md). Then

$$\rho(A, B) = 1 - \frac{\operatorname{var}(A - B)}{\operatorname{var}(A) + \operatorname{var}(B)}.$$

## Remarks

The source's claims beyond the statement above, quoted from Erb and Notredame (2016):

- Introduction, on the log-ratio variances: they are near zero when genes $i$ and $j$ stay roughly proportional, $x_i \simeq m x_j$ over the observations, with $m$ some real number.
- After Eq. (1): $\beta$ turns out to be the estimated slope, in absolute value, of the plot of $A_i$ against $A_j$, an estimate known as the standardized major axis estimate (Taskinen and Warton 2011).
- After Eq. (2): it specialises a coefficient that Lin (1989) put forward to assess how reproducible measurements are.

The source's other claims about the coefficient are stated on these pages:

- Eq. (2), p. 23, as the source's form of the coefficient: [Proportionality covariance formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-covariance-formula.md).
- Proposition 1 (ii), p. 24: [Proportionality pearson formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-pearson-formula.md).
- Proposition 1 (iii), p. 24: [Proportionality variance ratio formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-variance-ratio-formula.md) and [Proportionality reciprocal formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-reciprocal-formula.md).
- Proposition 1 (iv), p. 24: [Proportionality add sub slope formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-add-sub-slope-formula.md), with [Proportionality add sub](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-add-sub.md).
- Eq. (1): [Variance sub div pearson formula](../../../../../Probability/moments/proportionality-of-log-amounts/variance-sub-div-pearson-formula.md); and, after Proposition 1, p. 24, the equivalent expression for $\phi$: [Variance sub div proportionality formula](../../../../../Probability/moments/proportionality-of-log-amounts/variance-sub-div-proportionality-formula.md).
- p. 23: [Proportionality mem Icc](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-mem-icc.md) and [Proportionality log eq neg one iff](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-log-eq-neg-one-iff.md).

## Sources

- I. Erb, C. Notredame, "How should we measure proportionality on relative gene expression data?", Theory in Biosciences 135 (2016) 21–36, Eq. (2) and Proposition 1 (i), pp. 23–24, with the proof of Proposition 1 (i) in the Appendix, p. 32, <https://doi.org/10.1007/s12064-015-0220-8>, PMCID PMC4870310.
