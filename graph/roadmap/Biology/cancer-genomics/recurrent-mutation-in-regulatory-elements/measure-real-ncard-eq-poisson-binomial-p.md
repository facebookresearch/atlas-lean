# Null law of the number of samples mutated in a regulatory element

**Null law of the number of samples mutated in a regulatory element** (Corona et al. 2020).
Let $\mu$ be a probability measure and let $M_{k,b}$, for samples $k < S$ and base pairs
$b < n$ of a regulatory element, be mutually independent measurable events, the event $M_{k,b}$
that base pair $b$ is mutated in sample $k$ having probability $p_k$. Then the number
$X = \#\{k : \text{some } M_{k,b} \text{ occurs}\}$ of samples carrying at least one mutation in
the element has the Poisson-binomial law with success probabilities $1 - (1 - p_k)^n$: for every
$j \in \mathbb{N}$, $\mu\{X = j\} = \pi(j)$, where $\pi$ is the Poisson-binomial mass function of
the vector $\bigl(1 - (1 - p_k)^n\bigr)_{k < S}$.
