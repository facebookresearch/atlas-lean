# The test's p-value is the null probability of at least as many mutated samples

Let a
cohort of $S$ samples have $n_k$ noncoding single-nucleotide variants called in sample $k$ over
regions of interest covering $n_{\mathrm{cov}}$ base pairs. Let $\mu$ be a probability measure
and let $M_{k,b}$, for $k < S$ and base pairs $b < n$ of a regulatory element, be mutually
independent measurable events, the event $M_{k,b}$ that base pair $b$ is mutated in sample $k$
having probability $n_k / n_{\mathrm{cov}}$. Then for every $s \in \mathbb{N}$ the probability
that at least $s$ samples carry a mutation in the element is `elementPValue`, the upper tail at
$s$ of the Poisson-binomial law with success probabilities
$1 - (1 - n_k / n_{\mathrm{cov}})^n$.
