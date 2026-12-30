# Word model for the marked tiling rules

For every tiling system $\mathbb T$, the following instance is a model of $D_{\mathbb T}$ and $\Sigma_*$ in which the finish query holds only if $\mathbb T$ admits a tiling.

Keep exactly the database facts on the input predicates. Assign distinct fresh identifiers $[w]$ to the nonempty finite tile words $w$ with all consecutive pairs in $H$. Write $s(w),e(w)$ for the first and last tiles. Use exactly these further facts:

- $A([w],s(w),e(w))$ for each such word, $B([t],t)$ for each one-letter word, and $P([w],[wt],t)$ whenever $wt$ is an allowed extension.
- $K([u],[v])$ for equal-length words with $(u_j,v_j)\in V$ at every position $j$.
- $\mathrm{CTiling}([w],s(w))$ if $w$ is the bottom row of some nonempty finite rectangle satisfying all tiling requirements except that its bottom left tile need not be $b$.

## Depends on

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Database of a tiling system](tiling-system-database.md)
- [Database instance](../../dependencies-and-the-chase/instance.md)
- [Tiling rules with marked row extensions](tiling-rules-with-marked-row-extensions.md)
- [Piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md)
- [Query](../../conjunctive-queries-and-join-processing/conjunctive-queries/query.md)
- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Boolean finish query for candidate tilings](tiling-finish-query.md)

## Proof depends on

None.

## Expansion

Number words by increasing length and then lexicographically using tile codes. Verify the existential rules by taking the indicated word identifiers. Appending a pair of tiles grows both widths by one. Check that a candidate extension preserves the rectangle width and that a finish witness restores exactly the omitted condition.

## Sources

For the original row construction see G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, TODS accepted manuscript, §5, pp. 22–23. The possibly infinite word model is constructed here.
