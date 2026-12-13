# Evaluating a finite hidden Markov model family

Fix a [family of weights](hmmfamily.md) with $r$ hidden states and $K$ observable symbols. At a parameter value $\theta$, the associated [hidden Markov model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/hmm.md) has initial weights $\pi_\theta(i)$, transition weights $P_\theta(i,j)$ and emission weights $e_\theta(i,a)$. Evaluating the family selects these three arrays. It neither normalizes them nor estimates $\theta$ from data.

If the family is [regular](regular.md) and $\theta$ belongs to its parameter set, these weights describe a discrete-time chain started in stationarity. Its [likelihood](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/likelihood.md) for the symbols $y_0,\ldots,y_n$ is their joint probability, summed over all hidden paths of length $n+1$. Without the stochastic assumptions this is only a sum of real weights.

## Sources

- R. Douc, E. Moulines, J. Olsson and R. van Handel, [“Consistency of the maximum likelihood estimator for general hidden Markov models”](https://doi.org/10.1214/10-AOS834), *Annals of Statistics* 39 (2011), 474–513, §2.1, “Canonical setup and notation” (initial measure, transition kernel, observation kernel and finite-block likelihood), and §3.2 for the finite-state transition matrix. The probabilistic interpretation, not the unrestricted real-weight convention, uses stochastic kernels.
