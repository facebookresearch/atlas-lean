# Bias from truncating or discarding negative heritability estimates

Suppose a heritability estimate is approximately normal around a true value $\psi_0\ge0$,

$$\hat\psi\approx\psi_0+\sigma_0X,\qquad X\sim N(0,1),$$

with $\sigma_0>0$ the asymptotic standard deviation. Write $\Phi$ for the standard normal distribution function.

**Truncation at zero.** Replacing negative estimates by $0$, i.e. using $\max(\hat\psi,0)$, has bias

$$\mathbb E[\max(\psi_0+\sigma_0X,0)]-\psi_0=-\psi_0\,\Phi\!\left(-\frac{\psi_0}{\sigma_0}\right)+\frac{\sigma_0}{\sqrt{2\pi}}\,e^{-\psi_0^2/2\sigma_0^2}.$$

For $\psi_0>0$ it is positive and at most $\dfrac{\sigma_0^3}{\sqrt{2\pi}\,\psi_0^2}\,e^{-\psi_0^2/(2\sigma_0^2)}$. For $\psi_0=0$ it is a nonnegligible positive bias of approximately the same size as the standard error $\sigma_0$.

## Remarks

**The source's version.**

> Truncation at zero will at least be recognizable, whereas tacit rejection of negative estimates may leave no trace due to publication bias. If we have an ensemble of $\hat\psi$ estimates that have been selected to be nonnegative, the average has a conditioning bias that is identical to the expression in (5) divided by $\Phi(\psi_0/\sigma_0):=\mathbb{P}\{X>-\psi_0/\sigma_0\}$. In the special case $\mathit{\Psi}_0 = 0$, this doubles the bias relative to truncation.

— D. Steinsaltz, A. Dahl and K. W. Wachter (2020), section "Bias from rejecting negative heritability estimates", the second paragraph after Equation (5).

This claim does not hold for $\psi_0 > 0$; see the description for a counterexample.

## Sources

- D. Steinsaltz, A. Dahl, K. W. Wachter, *On negative heritability and negative estimates of heritability*, Genetics 215 (2020), 343–357, <https://doi.org/10.1534/genetics.120.303161>, PMCID PMC7268991 (section "Bias from rejecting negative heritability estimates": the normal approximation, Equation (5) and the two paragraphs after it).
