# Observational equivalence of two parameters

Fix a [finite hidden Markov model family](hmmfamily.md) and two parameter values $\theta,\theta'$. Write $L_\theta(y)$ for the total weight of the finite symbol word $y$ under the [model at $\theta$](to-hmm.md). The parameters are **observationally equivalent** when

$$
L_\theta(y)=L_{\theta'}(y)
$$

for every length $n+1$, $n\ge0$, and every word $y$ of that length. Equality on the single word seen in a dataset is not enough.

As an equality of weights this condition does not require the parameters to be admissible. For $\theta,\theta'$ in the parameter set of a [regular family](regular.md), the word weights are cylinder probabilities; equivalence then means equality of their stationary [observation laws](is-obs-law.md). It does not mean the two parameter values or their transition matrices must be equal.

## Sources

- R. Douc, E. Moulines, J. Olsson and R. van Handel, [“Consistency of the maximum likelihood estimator for general hidden Markov models”](https://doi.org/10.1214/10-AOS834), *Annals of Statistics* 39 (2011), 474–513. See §2.1 for finite-block likelihoods and §3.2, “Finite state models,” immediately after assumptions (F1)–(F4), for equivalence by stationary observation laws. Here the regular family supplies its stationary initial distributions.
