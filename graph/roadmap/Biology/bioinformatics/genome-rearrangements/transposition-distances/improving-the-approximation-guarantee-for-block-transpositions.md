# Improving the approximation guarantee for block transpositions

**Research target.** For a permutation $\pi$, let $\mathrm{OPT}(\pi)$ be the minimum number of exchanges of adjacent nonempty blocks needed to sort it into increasing order. A block keeps its internal order. Seek a polynomial-time algorithm $A$ returning a sorting sequence and a constant $1\le\rho<11/8$ such that, for every $\pi$,

$$
\mathrm{length}(A(\pi))\le\rho\,\mathrm{OPT}(\pi).
$$

Alternatively, establish a matching approximation barrier under an explicit complexity assumption. This asks for a guarantee relative to each input’s optimum, not the maximum distance at a given size.

## Depends on

- [Transposition of adjacent factors](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/transposition.md): the operation, with fixed endpoint markers outside the movable entries.
- [Feasible instances of SORTING BY TRANSPOSITIONS](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/rearrangement-and-tree-distances/sorting-by-transpositions-feasible.md): a sequence sorting the input within a given budget.
- [Approximation algorithms and approximation ratios](../../../../ComputerScience/approximation-algorithms/approximation-ratios-and-guarantees/approximation-algorithms-and-approximation-ratios.md): the minimization guarantee.

## Proof depends on

- [NP-hardness of attaining the breakpoint bound](hardness-of-attaining-the-breakpoint-bound.md): the exact decision problem.

## Expansion

- Algorithmic target: an input encoding, a feasible sorting algorithm, a polynomial running-time bound and the uniform approximation guarantee, including sorted inputs.
- Hardness target: a matching inapproximability bound with an explicit multiplicative gap and complexity assumption.

## Status

In their preprint of 3 October 2026, Silva, Kowada, Rocco and Walter report a ratio of $1.375=11/8$ and a limitation on obtaining a smaller ratio using the classical Bafna–Pevzner lower bound. They describe a limitation of that method, not a hardness threshold for all algorithms. This page does not certify the current best ratio or attribute the research target in this form to the authors.

## Sources

- [Luiz A. G. Silva, Luis A. B. Kowada, Noraí R. Rocco and Maria E. M. T. Walter, *Twisted Bracelets for Sorting by Transpositions: the Transposition Diameter of $S_{16}$*, arXiv:2609.17493v3 (2026)][silva2026bracelets], §1, pp. 1–2, for the reported ratio and the limitation of the lower-bound method. This is a preprint.

[silva2026bracelets]: https://arxiv.org/abs/2609.17493v3
