# The urn model of co-occurrence

For natural numbers $N$, $m_A$ and reals $p_1$, $p_2$, the
urn model on the $N$ sites $\{0, 1, \dots, N - 1\}$ gives an outcome $(A, B)$, a pair of sets of
sites, the mass $\binom{N}{m_A}^{-1}\prod_{i}\pi_i(A, B)$ when $|A| = m_A$, and $0$ otherwise, where
the product runs over the $N$ sites, $\pi_i(A, B)$ is $p_1$ or $1 - p_1$ for a site $i \in A$ as
$i \in B$ or not, and $p_2$ or $1 - p_2$ for a site $i \notin A$ as $i \in B$ or not. For an event
$E$, a relation between the two sets, the value at $E$ is the sum of the masses of the outcomes
$(A, B)$ with $E(A, B)$. For $m_A \le N$ and $0 \le p_1, p_2 \le 1$ the masses are nonnegative and
sum to $1$, they are the probabilities of the outcomes in the model in which species $A$ occupies a
uniformly random set of $m_A$ sites and species $B$ then occupies each site independently, with
probability $p_1$ where $A$ is present and $p_2$ where it is not, and the value at $E$ is the
probability of $E$ in that model.

## Sources

- introduced here, for the model of K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter", which is defined there for two species, the second occupying a site with probability $p_1$ or $p_2$ as the first is present there or not.
