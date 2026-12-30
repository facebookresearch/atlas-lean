# Finite-memory almost-sure winning for limit-average reward 1 in POMDPs is EXPTIME-complete

For a [POMDP](pomdp-limit-average-objectives.md) equipped with a reward function, with set of states $S$ and set of actions $A$, one can decide whether some finite-memory strategy is almost-sure winning for $\mathrm{LimAvg}_{=1}$, and construct such a strategy when one exists, in time $2^{O(|S| + |A|)}$, counting the steps of an algorithm that uses the transition probabilities only through their supports. The problem of deciding whether such a strategy exists is [EXPTIME-complete](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/exptimecomplete.md).

## Expansion

Pages needed: the collapsed strategy and the bound $2^{3|S| + |A|}$ on its memory, with the insufficiency of strategies based on beliefs; the belief-observation POMDP and the correspondence between finite-memory strategies of the given POMDP and memoryless randomized strategies of the new one; algorithms computing, in linear and in quadratic time, the observations from which safety and reachability objectives are won almost surely in belief-observation POMDPs; and the reduction from almost-sure safety, whose EXPTIME-hardness the source derives from Reif's results on two-player games of incomplete information.

## Depends on

- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)
- [EXPTIME-completeness](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/exptimecomplete.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: Theorem 3, p. 23; Theorem 2 and its proof, p. 14, for the memory bound, exponential memory and the insufficiency of belief-based strategies, with Example 1, p. 8; §3.3, p. 15, and Definition 4, p. 15, for the belief-observation POMDP and the outline of the algorithm; Lemma 16, p. 23, and the summary of the algorithm and its lower bound, p. 23, where the hardness is credited to Reif; §3.3, p. 16, where the source specifies the transitions of the belief-observation POMDP only by their supports, the exact values of the probabilities being irrelevant to this problem. <https://arxiv.org/abs/1308.4846v1>
