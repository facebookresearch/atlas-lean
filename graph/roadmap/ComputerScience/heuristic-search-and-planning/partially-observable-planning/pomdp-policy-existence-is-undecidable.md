# Policy existence for POMDPs is undecidable

The *policy-existence problem* asks, given a POMDP $M[\mathit{obs}]$ with rational transition probabilities and rewards and a threshold $\tau \in \mathbb{Q}_{\ge 0}$, whether its [minimal expected reward](minimal-expected-reward-of-a-pomdp.md) satisfies $\mathrm{MinExpRew}(M[\mathit{obs}]) \le \tau$. This problem is undecidable (Madani, Hanks and Condon; Konsta, Lluch Lafuente and Matheja, Proposition 1).

## Depends on

- [Minimal expected reward of a POMDP](minimal-expected-reward-of-a-pomdp.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Konsta, Lluch Lafuente and Matheja note that "Madani et al. [21] focus on maximal expected rewards. Their results can also be adapted to show that policy existence for minimal expected rewards is undecidable. To this end, note that the proofs only consider a single goal state with non-zero reward (see [21, Sec. 2.2.4]). In other words, the problem is already undecidable when considering (maximal) reachability probabilities. Furthermore, Madani et al. show that maximizing the probability of both reaching and avoiding goal states is undecidable. The latter can be viewed as a special case of minimizing the total expected reward." (footnote 10, in the appendix of the arXiv version), where [21] is O. Madani, S. Hanks and A. Condon, "On the undecidability of probabilistic planning and infinite-horizon partially observable Markov decision problems", AAAI/IAAI 1999, 541–548.

## Sources

- Alyzia-Maria Konsta, Alberto Lluch Lafuente and Christoph Matheja, "What Should Be Observed for Optimal Reward in POMDPs?", Computer Aided Verification (CAV 2024), Lecture Notes in Computer Science, pp. 373–394, 2024, <https://doi.org/10.1007/978-3-031-65633-0_17>; read in arXiv:2405.10768v2, <https://arxiv.org/abs/2405.10768v2>: Section 3.2, Definition 7 (the policy-existence problem) and Proposition 1, with footnote 10 of Appendix A.1.
