# Proportionality coefficient as scaled log-ratio variance

Let $A$ and $B$ be real random variables on a probability space, both square-integrable, with $\operatorname{var}(A) + \operatorname{var}(B) > 0$, and let

$$\rho(A, B) = \frac{\operatorname{var}(A + B) - \operatorname{var}(A - B)}{\operatorname{var}(A + B) + \operatorname{var}(A - B)}$$

be their [proportionality coefficient](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality.md). Then

$$\rho(A, B) = 1 - \frac{\operatorname{var}(A - B)}{\operatorname{var}(A) + \operatorname{var}(B)}.$$

## Remarks

The source's claims beyond the statement above, quoted from Erb and Notredame (2016):

- Introduction, p. 22, on the data: "due to the need for applying logarithms, we may want to consider the application of pseudocounts to the expression values or, alternatively, restrict the analysis to submatrices that do not contain zeroes."
- Introduction, p. 22, on the data matrix: "To make our treatment sufficiently general, we will consider our matrix an n-sample of a d-part random composition $(X_1,\ldots,X_d)$. In this setting, a gene corresponds to a (compositional) random variable."
- Introduction, p. 22, on the log-ratio variances: "These will be close to zero if genes $i$ and $j$ maintain an approximately proportional relationship $x_i \simeq m x_j$ across observations for some real value $m$."
- p. 23, before Eq. (1): "Let us start with defining the “absolute” random variables $A_i=\log(sX_i)$, where $s$ was defined in the introduction as the original absolute mRNA amount in a given condition."
- Eq. (1) and the sentence after it, p. 23: "$\phi(A_i,A_j):=\frac{\operatorname{var}(A_i-A_j)}{\operatorname{var}(A_i)}=1+\beta^2-2\beta r.$ Here, $\beta=\sqrt{\operatorname{var}(A_j)/\operatorname{var}(A_i)}$, and $r$ is the correlation coefficient between $A_i$ and $A_j$."
- After Eq. (1), p. 23: "Interestingly, $\beta$ happens to be the absolute value of the estimated slope when plotting $A_i$ and $A_j$ against each other. This estimate of the slope is known as standardized major axis estimate Taskinen and Warton (2011)."
- After Eq. (2), p. 23: "This is a special case of a coefficient that was proposed in the context of determining reproducibility of measurements Lin (1989)."

The source's other claims about the coefficient are stated on these pages:

- Eq. (2), p. 23, as the source's form of the coefficient: [Proportionality covariance formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-covariance-formula.md).
- Proposition 1 (ii), p. 24: [Proportionality pearson formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-pearson-formula.md).
- Proposition 1 (iii), p. 24: [Proportionality variance ratio formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-variance-ratio-formula.md) and [Proportionality reciprocal formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-reciprocal-formula.md).
- Proposition 1 (iv), p. 24: [Proportionality add sub slope formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-add-sub-slope-formula.md), with [Proportionality add sub](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-add-sub.md).
- Eq. (1), quoted above: [Variance sub div pearson formula](../../../../../Probability/moments/proportionality-of-log-amounts/variance-sub-div-pearson-formula.md); and, after Proposition 1, p. 24, "more explicitly, we have $\phi=(1-\rho)(1+\beta^2)$": [Variance sub div proportionality formula](../../../../../Probability/moments/proportionality-of-log-amounts/variance-sub-div-proportionality-formula.md).
- p. 23, the coefficient has "a range from −1 to 1 (where −1 is attained for $sX_i$ reciprocal to $sX_j$)": [Proportionality mem Icc](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-mem-icc.md) and [Proportionality log eq neg one iff](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-log-eq-neg-one-iff.md).

## Sources

- I. Erb, C. Notredame, "How should we measure proportionality on relative gene expression data?", Theory in Biosciences 135 (2016) 21–36, Eq. (2) and Proposition 1 (i), pp. 23–24, with the proof of Proposition 1 (i) in the Appendix, p. 32, <https://doi.org/10.1007/s12064-015-0220-8>, PMCID PMC4870310.
