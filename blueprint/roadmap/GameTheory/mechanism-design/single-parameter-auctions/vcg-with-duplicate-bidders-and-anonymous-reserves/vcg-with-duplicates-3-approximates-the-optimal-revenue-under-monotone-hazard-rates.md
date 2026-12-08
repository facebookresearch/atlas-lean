# VCG with duplicates 3-approximates the optimal revenue under monotone hazard rates

In a downward-closed [single-parameter environment](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md) with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ has a monotone hazard rate, the expected revenue of [VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md) is at least one third of the expected revenue of every individually rational mechanism $M$ with measurable rules and integrable payments in the original environment.

## Proof sketch

Fix a pair $i, i'$ and the other bids. The pair acts as one bidder with value $\max\{v_i, v_{i'}\}$, so there is a threshold $t$ such that the higher of $v_i, v_{i'}$ wins when it exceeds $t$ and neither wins when both are below $t$. By the lemma on two draws, the pair's expected virtual value given the other bids is at least one third of its expected value. A winner of the pair pays at least the value of its partner, since swapping them is feasible, so every winner pays at least the lowest value of its distribution, and Myerson's lemma in the duplicated environment gives $\mathbb{E}[\mathrm{VCG}]$ $\ge \tfrac13\,\mathbb{E}[\sum_{i=1}^{2n} v_i x_i]$. This is the expected maximum surplus of the duplicated environment, which is at least that of the original environment, which bounds the revenue of every individually rational mechanism there.

## Depends on

- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)
- [Duplicated environments and VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md)

## Proof depends on

- [Virtual value of the better of two monotone-hazard-rate draws](virtual-value-of-the-better-of-two-monotone-hazard-rate-draws.md)
- [Myerson's lemma for single-parameter environments](../vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments.md)
- [A VCG winner pays at least the value of a bidder it could be swapped for](../vcg-with-monopoly-reserves/a-vcg-winner-pays-at-least-the-value-of-a-bidder-it-could-be-swapped-for.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.1, Theorem 4.2 and its proof.
