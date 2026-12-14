# Bias from truncating or discarding negative heritability estimates

Let $\psi_0\ge0$ and $\sigma_0>0$, and let $\hat\psi=\psi_0+\sigma_0X$ with $X\sim N(0,1)$. Write $a=\psi_0/\sigma_0$, $\Phi$ for the standard normal distribution function and $\varphi$ for its density.

**Truncation at zero.** The bias $b_T=\mathbb E[\max(\hat\psi,0)]-\psi_0$ of replacing negative estimates by $0$ is

$$b_T=-\psi_0\,\Phi(-a)+\sigma_0\,\varphi(a).$$

For $\psi_0>0$, $0<b_T\le\dfrac{\sigma_0^3}{\sqrt{2\pi}\,\psi_0^2}\,e^{-\psi_0^2/(2\sigma_0^2)}$. For $\psi_0=0$, $b_T=\sigma_0/\sqrt{2\pi}$.

**Discarding negative estimates.** The selection probability is $\mathbb P\{\hat\psi\ge0\}=\Phi(a)$, and the bias $b_D=\mathbb E[\hat\psi\mid\hat\psi\ge0]-\psi_0$ of averaging only the nonnegative estimates is

$$b_D=\frac{\sigma_0\,\varphi(a)}{\Phi(a)}=\frac{b_T+\psi_0\,\Phi(-a)}{\Phi(a)}.$$

For $\psi_0=0$, $b_D=2\sigma_0/\sqrt{2\pi}=2b_T$. For $\psi_0>0$, $b_T/\Phi(a)<b_D$.

## Remarks

**The source's claims beyond the statement above.**

D. Steinsaltz, A. Dahl and K. W. Wachter (2020), section "Bias from rejecting negative heritability estimates", the first paragraph after Equation (5): "When $\mathit{\Psi}_0 = 0$ we have a nonnegligible positive bias of approximately the same size as the SE $\sigma_0$, and will thus be highly relevant for any statistical tests of the null hypothesis $\mathit{\Psi}_0 = 0$."

> Truncation at zero will at least be recognizable, whereas tacit rejection of negative estimates may leave no trace due to publication bias. If we have an ensemble of $\hat\psi$ estimates that have been selected to be nonnegative, the average has a conditioning bias that is identical to the expression in (5) divided by $\Phi(\psi_0/\sigma_0):=\mathbb{P}\{X>-\psi_0/\sigma_0\}$. In the special case $\mathit{\Psi}_0 = 0$, this doubles the bias relative to truncation.

— D. Steinsaltz, A. Dahl and K. W. Wachter (2020), section "Bias from rejecting negative heritability estimates", the second paragraph after Equation (5).

The source states this without proof. It does not hold for $\psi_0 > 0$; see the description for a counterexample.

## Sources

- D. Steinsaltz, A. Dahl, K. W. Wachter, *On negative heritability and negative estimates of heritability*, Genetics 215 (2020), 343–357, <https://doi.org/10.1534/genetics.120.303161>, PMCID PMC7268991 (section "Bias from rejecting negative heritability estimates": the normal approximation, Equation (5) and the two paragraphs after it).
