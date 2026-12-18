# Regularity of a finite hidden Markov model family

A [family](hmmfamily.md) has $r$ hidden states, $K$ observable symbols, and parameter set $\Theta\subseteq\mathbb R^p$. Regularity requires $\Theta$ to be nonempty and compact. For each choice of indices, the transition entry $P_\theta(i,j)$, emission entry $e_\theta(i,a)$ and initial weight $\pi_\theta(i)$ must be continuous functions of $\theta$ on $\Theta$.

For every $\theta\in\Theta$, each transition row and each emission row has strictly positive entries and sums to one. The initial vector is nonnegative and sums to one. It is stationary for the transition matrix, meaning that for each hidden state $j$,

$$
\sum_i \pi_\theta(i)P_\theta(i,j)=\pi_\theta(j).
$$

These are conditions on the model, not on the counts in a realized sequence. They do not require [observationally equivalent parameters](equiv.md) to be equal; identifiability is an additional assumption for [consistency at a single parameter](tendsto-mle-of-identifiable.md).

## Sources

- R. Douc, É. Moulines and T. Rydén, [“Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime”](https://doi.org/10.1214/009053604000000021), *Annals of Statistics* 32 (2004), 2254–2304. Compare §2 (compact parameter set), §4, assumption (A4) (parameter continuity), and §5, assumption (A5) (identifiability). The finite positive model above states its stochastic and stationary conditions explicitly.
