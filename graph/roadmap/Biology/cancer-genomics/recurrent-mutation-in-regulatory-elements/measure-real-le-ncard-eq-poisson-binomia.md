# Upper tail of the number of samples mutated in a regulatory element

Let $\mu$ be a
probability measure and let $M_{k,b}$, for samples $k < S$ and base pairs $b < n$ of a
regulatory element, be mutually independent measurable events, the event $M_{k,b}$ that base
pair $b$ is mutated in sample $k$ having probability $p_k$. Then for every $s \in \mathbb{N}$
the probability that at least $s$ samples carry a mutation in the element is the
Poisson-binomial upper tail

$$\mu\{X \ge s\} = \sum_{j = s}^{S} \pi(j),$$

where $X = \#\{k : \text{some } M_{k,b} \text{ occurs}\}$ and $\pi$ is the Poisson-binomial mass
function of the vector $\bigl(1 - (1 - p_k)^n\bigr)_{k < S}$.
