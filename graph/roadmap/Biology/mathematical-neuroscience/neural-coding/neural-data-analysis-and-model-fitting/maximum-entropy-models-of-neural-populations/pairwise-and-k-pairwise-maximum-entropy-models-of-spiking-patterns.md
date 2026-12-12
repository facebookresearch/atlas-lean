# Pairwise and K-pairwise maximum entropy models of spiking patterns

Record which of $N$ neurons spike in a time bin as a pattern $\sigma = (\sigma_1, \dots, \sigma_N) \in \{0, 1\}^N$, with $\sigma_i = 1$ exactly when neuron $i$ spikes, and write $K(\sigma) = \sum_i \sigma_i$ for the number of neurons that spike. For real fields $h_i$ on the neurons, real couplings $J_{ij}$ on the pairs of neurons $i < j$, each pair counted once, and a real potential $V : \{0, \dots, N\} \to \mathbb{R}$ on the counts, the *K-pairwise law* gives each pattern the probability

$$P_{K2}(\sigma) = \frac{1}{Z}\, e^{-E(\sigma)}, \qquad -E(\sigma) = \sum_{i} h_i \sigma_i + \sum_{i < j} J_{ij}\, \sigma_i \sigma_j + V\big(K(\sigma)\big), \qquad Z = \sum_{\sigma \in \{0,1\}^N} e^{-E(\sigma)}.$$

## Remarks

The paper uses $\pm1$ spins (p. 3). Here $V=0$ gives the pairwise model (Eq. (19), p. 6), the general potential gives the K-pairwise model (Eq. (20), p. 8), and the $K=0$ mass is the probability of silence (p. 13). This definition does not assert existence or uniqueness of fitted parameters (compare Eqs. (1)–(4), p. 3).

## Sources

- G. Tkačik, O. Marre, D. Amodei, E. Schneidman, W. Bialek, M. J. Berry II, "Searching for collective behavior in a large network of sensory neurons", *PLoS Computational Biology* 10(1) (2014), e1003408, <https://doi.org/10.1371/journal.pcbi.1003408> (PMC3879139): Eqs. (1)–(4) (maximum entropy construction, p. 3), Eq. (19) (pairwise model, p. 6), Eq. (20) (K-pairwise model, p. 8), Eqs. (25)–(26) (effective field, p. 10) and p. 13 (the silent pattern).
