# Stopped jump chain of the ancestral line count with recombination

Fix a real recombination parameter $\rho>0$ and an integer $m\ge 2$. Write $\mathbb P_m$ for the
[Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)
of the following discrete chain $X_0,X_1,\ldots$ on the positive integers, with all subsets measurable.
Start at $X_0=m$. From $i\ge 2$ the only possible steps and their probabilities are

$$
i\longrightarrow i+1:\quad \frac{\rho}{\rho+i-1},
\qquad
i\longrightarrow i-1:\quad \frac{i-1}{\rho+i-1}.
$$

The upward step represents a recombination and the downward step a coalescence. Stop counting
jumps at the first visit to $1$: the chain stays at $1$ thereafter.

## Depends on

- [Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Sources

- Rick Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=112), 2nd ed., Springer (2008), §3.4, proof of Theorem 3.10, pp. 103–104 (jump probabilities and the absorbing boundary).
