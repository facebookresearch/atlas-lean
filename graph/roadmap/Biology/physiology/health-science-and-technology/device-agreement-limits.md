# Estimated limits of agreement for paired devices

Limits of agreement summarize how far the readings of two methods may differ on an individual subject. Unlike a confidence interval for the mean difference, they describe the spread of individual differences, in the instruments' original units.

For a sample of $n\ge2$ independent subjects with one pair each, take the vertical coordinates $d_i$ from the difference-versus-mean plot with device A minus device B. Define the estimated bias $\bar d$ and sample standard deviation $s_d$ by

$$
\bar d=\frac{1}{n}\sum_{i=1}^{n}d_i,\qquad s_d=\sqrt{\frac{1}{n-1}\sum_{i=1}^{n}(d_i-\bar d)^2}.
$$

**Definition.** The estimated 95% limits of agreement, using the 1.96 convention, are $\bar d-1.96s_d$ and $\bar d+1.96s_d$. Interpret them as estimates of population limits when differences are approximately normal with approximately constant bias and spread over the measurement range. Normality is an assumption about **differences**, not about either device's readings. These sample limits do not guarantee that 95% of this sample or of a future sample falls inside them.

In Bland and Altman's 17 first-reading pairs, Wright minus mini-Wright has mean −2.12 and sample standard deviation 38.77 L/min. The 1.96 limits are approximately −78.10 and 73.86 L/min. One observed difference (−81 L/min) falls below the lower limit. The published worked example rounds the multiplier to 2; its limits therefore differ. Whether the discrepancies matter requires a tolerance justified for the intended use, not a correlation coefficient or a test of zero bias.

## Depends on

- [A difference-versus-mean plot for two clinical devices](paired-device-differences.md)

## Proof depends on

None; these are estimators, not a finite-sample coverage theorem.

## Sources

- J. M. Bland and D. G. Altman, [Statistical methods for assessing agreement between two methods of clinical measurement](https://www-users.york.ac.uk/~mb55/meas/ba.pdf), *The Lancet* (1986), Table 1, “Measuring agreement” and “Precision of estimated limits of agreement.”
