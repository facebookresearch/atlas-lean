# Ladder-height (integrated-tail) distribution

The integrated-tail distribution of a claim law is the law of each descending ladder height of the classical surplus process; it is the building block of the Pollaczek–Khinchine formula and of many estimates of the ruin probability for large initial capital.

**Setting.** Let $F$ be a distribution function on $[0,\infty)$ with $F(0)<1$, tail $\overline{F}(y)=1-F(y)$ and finite mean

$$
\mu=\int_0^\infty \overline{F}(y)\,dy\in(0,\infty).
$$

**Definition (integrated-tail distribution).** The integrated-tail (ladder-height) distribution of $F$ is

$$
F_I(x)=\frac{1}{\mu}\int_0^x \overline{F}(y)\,dy\quad(x\ge 0),\qquad F_I(x)=0\quad(x<0).
$$

It is absolutely continuous with density $\overline{F}(x)/\mu$ and tail $\overline{F_I}(x)=\mu^{-1}\int_x^\infty\overline{F}(y)\,dy$. Its mean is $\mu_2/(2\mu)$ when $\mu_2=\int_0^\infty y^2\,dF(y)<\infty$, and $F_I=F$ when $F$ is exponential.

**Interpretation.** In the compound Poisson risk model with claim law $F$, Poisson rate $\lambda>0$ and premium rate $c>\lambda\mu$, the successive amounts by which the surplus drops below its previous minimum are i.i.d. with law $F_I$, and each new minimum is reached with probability $\lambda\mu/c$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [S. Asmussen, H. Albrecher, Ruin Probabilities, 2nd ed., World Scientific (2010)](https://doi.org/10.1142/7431)
