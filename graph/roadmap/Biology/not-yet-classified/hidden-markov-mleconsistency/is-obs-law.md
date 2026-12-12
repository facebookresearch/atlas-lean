# Observation law of a finite hidden Markov model

A single data record is a sequence of observable symbols; the hidden-state path is not recorded. Fix a [family](hmmfamily.md), a parameter $\theta$, and a measure $Q$ on infinite symbol sequences. For a finite word $y=(y_0,\ldots,y_n)$ let $C_y$ be the cylinder of sequences whose first $n+1$ symbols are $y$. Write $L_\theta(y)$ for the [likelihood](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/likelihood.md) obtained by summing hidden-path weights in the [model at $\theta$](to-hmm.md).

The observation-law condition is the following identity for **every** $n\ge0$ and every such word:

$$
Q_{\mathbb R}(C_y)=L_\theta(y).
$$

Here $Q_{\mathbb R}$ denotes the real-valued measure of the cylinder (with the extended-real value $+\infty$ sent to zero). The equation itself does not impose normalization. If $Q$ is a probability measure, the family is [regular](regular.md), and $\theta$ belongs to its parameter set, it says that $Q$ has the stationary observation probabilities of $\theta$. The frequencies of words in one recorded sequence are not inputs to this identity.

## Sources

- R. Douc, E. Moulines, J. Olsson and R. van Handel, [“Consistency of the maximum likelihood estimator for general hidden Markov models”](https://doi.org/10.1214/10-AOS834), *Annals of Statistics* 39 (2011), 474–513, §2.1, “Canonical setup and notation”: observation marginal, stationary initial law and finite-block likelihood $p^\rho(y_s^t;\theta)$. The probability interpretation above is its finite-state, finite-symbol case.
