# Endpoint sufficiency for a Gaussian drift prior

**Lemma (Drugowitsch et al., Eq. (26)).** Let the signed drift $D$ have distribution $N(0,s^2)$ with $s>0$, where $N(m,v)$ denotes the normal law with mean $m$ and variance $v$. Given $D=d$, let the observed increments $Y_1,\ldots,Y_n$ be independent with law $N(d\delta,\delta)$ for a sampling interval $\delta>0$ and an integer $n\ge 1$. Set $t=n\delta$ and $X_t=\sum_{i=1}^{n}Y_i$. The posterior law of $D$ given the observed increments is

$$
N\left(\frac{X_t}{t+s^{-2}},\frac{1}{t+s^{-2}}\right).
$$

Thus the observations enter the posterior only through $X_t$ and the elapsed time $t$.

Multiplying the Gaussian prior density by the conditional increment densities gives a posterior density proportional, as a function of $d$, to $\exp(dX_t-(t+s^{-2})d^2/2)$. Completing the square gives the stated law.

## Sources

- J. Drugowitsch, R. Moreno-Bote, A. K. Churchland, M. N. Shadlen, and A. Pouget, “The cost of accumulating evidence in perceptual decision making,” *Journal of Neuroscience* 32(11) (2012), 3612–3628, p. 3621, “Accumulation of evidence,” Eq. (26), and p. 3622, discussion of sufficiency following Eq. (27). <https://doi.org/10.1523/JNEUROSCI.4010-11.2012>
