# A tiling forces the finish query

If $\mathbb T$ admits a tiling, every model of its database $D_{\mathbb T}$ and the marked rules $\Sigma_*$ satisfies the Boolean finish query. This includes models that reuse witnesses and models with additional input facts.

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

Choose witnesses successively for the nonempty prefixes of each actual row. Keep those choices for both adjacent row comparisons. Induct on prefix length to obtain $K$ for corresponding prefixes, then on the number of rows to obtain $\mathrm{CTiling}$ for the current bottom row. Check a single row without using a vertical edge.

## Sources

For the original row construction see G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, TODS accepted manuscript, §5, pp. 22–23. The argument in arbitrary models is derived here.
