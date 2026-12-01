# Tail ratio and tail risk of a random variable

Let $z$ be a real random variable with finite, positive standard deviation $\operatorname{stdev}(z)$, and let $\Phi$ be the distribution function of the standard normal distribution. For $\tau > 0$, the *tail ratio* of $z$ is

$$r_z(\tau) = \frac{\log \Pr\bigl(z < \mathbb E[z] - \tau \cdot \operatorname{stdev}(z)\bigr)}{\log \Phi(-\tau)}.$$

The random variable $z$ *exhibits tail risks* (relative to the normal distribution) if $r_z(\tau) \to 0$ as $\tau \to \infty$.

The ratio compares the probability of a decline of at least $\tau$ standard deviations with the same probability for a standard normal variable. When that probability lies in $(0, 1)$, $r_z(\tau) < 1$ exactly when the decline is more likely than under the normal distribution, since both logarithms are negative. By this page's convention the ratio is $+\infty$ when the probability in the numerator is zero and $0$ when it is one; the source says only that the ratio is positive, for the variables it considers. If $z$ is normally distributed, then $(z - \mathbb E[z])/\operatorname{stdev}(z)$ is standard normal, so $\Pr(z < \mathbb E[z] - \tau \cdot \operatorname{stdev}(z)) = \Phi(-\tau)$ and $r_z(\tau) = 1$ for every $\tau$: a normal variable exhibits no tail risks; Section II.A of the source discusses distributions with light tails that exhibit tail risks.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section I (the economy, Proposition 1 and the Domar weights), Section II.A (equation (4), Definitions 1 and 2) and Section II.B (the tail ratios $R_n(\tau_n)$ and Definition 3).
