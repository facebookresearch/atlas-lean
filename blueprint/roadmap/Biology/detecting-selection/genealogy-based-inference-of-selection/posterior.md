# Posterior marginal of the frequency state in an epoch

For lineage data $D$, state
frequencies `freq`, a trajectory chain $c$, $n + 1$ epochs, an epoch $i$ and a state $y$, the
weight of the state paths with $x_i = y$ divided by the likelihood:

$$P(X_i = y \mid C, s) = \frac{\sum_{x : x_i = y} P(C \mid X = x)\, P(X = x \mid s)}
  {P(C \mid s)},$$

with the trajectory weights $P(X = x \mid s)$ (probabilities when `init` and each `trans i y`
are probability vectors). The value is $0$ when the likelihood is $0$.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (10) (left side).
