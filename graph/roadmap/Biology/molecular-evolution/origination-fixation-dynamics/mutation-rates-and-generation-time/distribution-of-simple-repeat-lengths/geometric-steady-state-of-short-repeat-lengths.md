# Geometric steady state of short repeat lengths under two-way substitution

Model a genome as a sequence of $n$ units, numbered $0, \dots, n - 1$, each either a motif unit $A$ or a non-motif unit $B$, evolving in continuous time under motif-unit substitutions alone, with length-changing indels neglected: the units change one at a time, each independently turning from $B$ into $A$ (lengthening a repeat of $A$) at rate $\mu > 0$ and from $A$ into $B$ (shortening it) at rate $\nu > 0$ ([the rate matrix of the sequence](../../seq-rate.md)). Let $p_A = \mu/(\mu+\nu)$ and $p_B = \nu/(\mu+\nu)$. A configuration has an uninterrupted [tract](../../is-tract.md) of exactly $L$ units $A$ at position $i$ when units $i$ and $i + L + 1$ are $B$ and the $L$ units between them are $A$. Then for every [stationary law](../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md) $\rho$ of this chain (a probability vector on the configurations with $\rho Q = 0$ for its rate matrix $Q$) and all $i, L$ with $i + L + 1 < n$, the configurations with such a tract at position $i$ have total probability

$$p_B^2\, p_A^{L} \;=\; \left( \frac{\nu}{\mu+\nu} \right)^{2} \left( \frac{\mu}{\mu+\nu} \right)^{L},$$

which, as a function of $L$, is proportional to $\left( \mu/(\mu+\nu) \right)^{L}$, a geometric law in $L$.

## Sources

- R. J. McGinty, D. J. Balick, S. M. Mirkin, S. R. Sunyaev, "Inherent instability of simple DNA repeats shapes an evolutionarily stable distribution of repeat lengths", *Nature Communications* 16 (2025), <https://doi.org/10.1038/s41467-025-66725-5> (PMC12769509). Results and Methods, "Analytic modeling of repeat length dynamics", short-repeat regime, Equation (8), and long-repeat regime.
