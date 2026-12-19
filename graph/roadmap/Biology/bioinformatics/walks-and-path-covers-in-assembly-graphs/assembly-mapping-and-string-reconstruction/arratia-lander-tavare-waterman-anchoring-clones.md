# Arratia-Lander-Tavare-Waterman genomic mapping by anchoring random clones

For physical mapping in which random clones are anchored by hybridization to randomly placed unique probes, a clone is anchored with probability 1 − exp(−μL), which determines the density of anchored clones and is the starting point for the expected numbers of islands, coverage and gaps.

Model the genome as the real line, with clone left ends forming a stationary Poisson process of rate $\rho$, clones of fixed length $L>0$, and anchors forming an independent stationary Poisson process of rate $\mu$. A clone is anchored if it contains at least one anchor; anchored clones sharing an anchor are linked, and islands are maximal linked sets.

**Theorem (Arratia–Lander–Tavaré–Waterman, 1991).** Under the hypotheses above, each clone is anchored with the probability below, and anchored clones have left ends of intensity $\rho(1-e^{-\mu L})$ per unit length:

$$
\mathbb P(\text{a clone is anchored})=1-e^{-\mu L},\qquad \mathbb E\big[\#\{\text{anchored clones starting in }[0,1]\}\big]=\rho\,\big(1-e^{-\mu L}\big).
$$

The anchoring probability is the probability that a Poisson process of rate $\mu$ puts at least one point in an interval of length $L$, and the intensity follows by averaging over the clone process. The source builds on these quantities to derive the expected number of islands, the covered fraction and the gap distribution; those formulas are not restated here. On a finite genome, clones overlapping an end have a smaller anchoring probability.

## Depends on

None.

## Proof depends on

- [Point counts of a Poisson point process are Poisson](../../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary Poisson models of clone and anchor positions.
2. Anchoring probability and the intensity of anchored clones.
3. Renewal arguments for islands, coverage and gaps.

## Sources

- [R. Arratia, E. S. Lander, S. Tavare and M. S. Waterman, *Genomic mapping by anchoring random clones: A mathematical analysis*, Genomics (1991)](https://doi.org/10.1016/0888-7543(91)90004-x)
