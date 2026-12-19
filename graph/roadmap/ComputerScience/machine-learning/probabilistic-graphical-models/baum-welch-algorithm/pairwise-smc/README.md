# Pairwise SMC hidden states and transitions

The pairwise sequentially Markovian coalescent (PSMC) uses two partitions.
A bin groups neighbouring bases of a diploid genome into one observation.
A time interval groups possible ages of the common ancestor of the two
copies into one hidden state.

- [PSMC observations from a diploid consensus](bin-observations.md)
- [Time grid and hidden states of PSMC](time-grid.md)
- [PSMC transition density conditional on recombination](recombination-density.md)

The second partition raises a question independent of how the genome is
scored: which distribution does a chain fitted to consecutive interval
labels preserve? The first-order case of the block law below concerns
that question, not the probability of an entire observed sequence.

- [Markov approximation of a stationary sequence](markov-approximation.md)
- [Invariant block law of the Markov approximation](invariant-block-law.md)
- [Stationary interval discretization of pairwise coalescence times](stationary-intervals.md)

## Related topics

- [Likelihood of the observations](../../hidden-markov-models/likelihood.md)
- [The forward algorithm computes the likelihood](../../hidden-markov-models/likelihood-eq-sum-forward.md)
- [The likelihood from the forward and backward variables](../../hidden-markov-models/likelihood-eq-sum-forward-mul-backward.md)
- [One Baum-Welch step](../em-step.md) gives the unrestricted update for positive parameters and sufficiently rich data. PSMC instead ties size parameters across intervals and uses Powell's numerical method in the maximization step.

## Sources

- H. Li and R. Durbin, [*Inference of Human Population History From Whole Genome Sequence of A Single Individual*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/), PMC author manuscript, Fig. 1a and Online Methods, [consensus calling](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S5), last paragraph, [PSMC overview](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S7) and [parameter fitting](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S9), first two paragraphs, for the two partitions and the fitting procedure; published version: *Nature* 475 (2011), 493–496 (not read; unverified).
- B. C. Geiger, [*A Sufficient Condition for a Unique Invariant Distribution of a Higher-Order Markov Chain*](https://arxiv.org/pdf/1611.05219v2), arXiv version 2, §2, Definition 2 and Lemma 1, pp. 4–5, for the finite-alphabet approximation; published version: *Statistics & Probability Letters* 130 (2017) (not read; unverified).
