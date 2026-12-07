# Weights of the frequency trajectory

On a set $\sigma$ of frequency states, the initial
weight `init y` of each state $y$ in epoch $0$ (the present) and the transition weight
`trans i y z` from state $y$ in epoch $i$ to state $z$ in the older epoch $i + 1$, arbitrary real
numbers. When `init` and each `trans i y` are probability vectors, they define a Markov chain:
`init` is the law of $X_0$ and `trans i y z` is the probability of $X_{i+1} = z$ given
$X_i = y$. The source writes the law of the trajectory from $X_K = 0$ forward in time, with the
transition probabilities $P(X_i \mid X_{i+1}, s)$ of a discretized Wright–Fisher model; written
from the present, the same law has probability vectors `init` and `trans i y`.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, "Marginalizing the hidden allele frequency states" ($P(X \mid s)$), and S1 Text, Sections 1.2 and 1.3.
