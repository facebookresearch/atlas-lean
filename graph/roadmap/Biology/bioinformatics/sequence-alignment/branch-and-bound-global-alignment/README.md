# Branch-and-bound global alignment

Exact global pairwise alignment by best-first search over partial alignments, with score bounds that let branches be pruned without losing optimality.

For integer match, mismatch and linear gap scores $M > 0$, $M_s < 0$ and $G < 0$, the
[fitness bounds and safe pruning theorem](../branch-and-bound-alignment-bounds/fitness-bounds-and-safe-pruning.md)
gives the same optimum as the [Needleman–Wunsch table](../pairwise-sequence-alignment/nw-tab-eq-nw-score.md).
At a node with prefix score $p$ and remaining lengths $u,v$, write $x = \min(u,v)$ and $y = |u-v|$.
The [fitness pair](fitness.md) lists the upper estimate first:

$$
(T_{\max}, T_{\min}) = (p + xM + yG,\ p + xM_s + yG).
$$

The upper estimate bounds every completion from above. The lower estimate bounds the best
completion from below, not necessarily every completion. The changes to the pair are
$(0,M-M_s)$ for a match, $(M_s-M,0)$ for a mismatch, $(0,0)$ for a gap that shrinks $y$,
and $(2G-M,2G-M_s)$ for a gap that widens $y$.

- [Low order value optimization for structural alignment](low-order-value-optimization-for-structural-alignment/README.md)
- [Scores](scores.md)
- [Subst](subst.md)
- [Future](future.md)
- [Fitness](fitness.md)
- [Seed](seed.md)
- [Score](score.md)
- [Node](node.md)
- [Move](move.md)
- [Moves](moves.md)
- [Extend](extend.md)
- [Children](children.md)
- [Upper](upper.md)
- [Beats](beats.md)
- [Rank](rank.md)
- [Search](search.md)
- [Align](align.md)
- [Atom positions](position.md)
- [STRUCTAL pair score](pair-score.md)
- [STRUCTAL pair scores are positive](pair-score-pos.md)
- [STRUCTAL pair scores are at most 20](pair-score-le-twenty.md)
- [Coincident atoms score 20](pair-score-zero.md)
- [The pair score decreases with the distance](pair-score-le-pair-score.md)
- [The pair score strictly decreases with the distance](pair-score-lt-pair-score.md)
- [Gap count from a gap state](gap-count-aux.md)
- [Number of gaps](gap-count.md)
- [Gaps are affine-gap openings](gap-count-eq-neg-affine-score.md)
- [Score of an alignment column](match-score.md)
- [STRUCTAL score](structal-score.md)
- [Bijective monotone correspondences](correspondence.md)
- [All-gap alignment](gap-alignment.md)
- [The all-gap alignment is an alignment](is-alignment-gap-alignment.md)
- [Scores of the bijective correspondences](dp-scores.md)
- [The alignment objective is the best bijective score](is-greatest-lovo-max-dp-scores.md)
- [Diagonal alignment](diagonal.md)
- [A perfect alignment scores 20 n](structal-score-diagonal.md)
- [Bijective correspondences have smooth scores](cont-diff-dp-scores.md)
- [Score of a non-bijective correspondence](nb-score.md)
- [Nearest-atom correspondence](is-nearest.md)
- [A nearest-atom correspondence exists](exists-is-nearest.md)
- [The nearest-atom correspondence maximizes every distance-decreasing score](score-le.md)
- [The nearest-atom correspondence maximizes the STRUCTAL pair sum](nb-score-le.md)
- [Scores of the non-bijective correspondences](nb-scores.md)
- [The active non-bijective correspondences are the nearest-atom ones](mem-active-max-nb-scores-iff.md)
- [Non-bijective correspondences have smooth scores](cont-diff-nb-scores.md)
- [Sum of squared distances of corresponding atoms](sum-sq-dist.md)
- [Procrustes superposition](is-procrustes-superposition.md)
- [Procrustes superposition does not maximize the score](exists-is-procrustes-superposition-lt-st.md)

## Remarks

The source's claims beyond the statement above. The speed-up of FOGSAA over the quadratic table
on similar sequences is attributed to pruning (not read; unverified). The correctness theorem
compares scores, not running times.

## Sources

- A. Chakraborty and S. Bandyopadhyay, "FOGSAA: Fast Optimal Global Sequence Alignment Algorithm", Scientific Reports 3 (2013) 1746, <https://doi.org/10.1038/srep01746>, PMCID PMC3638164. Definitions of Present, Future and Fitness Scores; Lemmas 1–4 and Corollary 1 (not read; unverified).
