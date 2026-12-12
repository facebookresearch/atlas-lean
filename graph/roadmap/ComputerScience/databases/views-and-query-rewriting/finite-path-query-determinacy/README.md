# Finite path query determinacy

Even when every view and the target are finite unions of conjunctive path queries, no algorithm decides whether the views determine the target. “Finite” describes the languages here. Restricting the databases to finite graphs gives a second decision problem, also undecidable.

The reduction constructs only acyclic graphs, so the authors obtain their result for both simple-path and all-paths semantics. The finite languages use union and concatenation without Kleene star, placing this case inside positive first-order queries. This strengthens [undecidability for arbitrary regular path queries](../determinacy-of-regular-path-queries-is-undecidable.md). By contrast, Afrati's decidability result applies when the target and every view are single-word queries.

## The decision problem

- [Regular path queries and finite path languages](path-queries.md)
- [Determinacy of finite regular path queries is undecidable](undecidability.md)

## Counterexamples as a game

- [Red and green copies of a path query](red-green-requests.md)
- [Red–green counterexamples to determinacy](red-green-counterexamples.md)
- [The two-player game of Escape](escape-game.md)
- [Winning Escape characterizes unrestricted non-determinacy](escape-and-determinacy.md)

## The source of undecidability

- [The empty-tape outputs 1 and 0 are recursively inseparable](machine-output-inseparability.md)
- [Proper shadings of square grids](grid-shadings.md)
- [Finite shadability and absence of any shading are recursively inseparable](tiling-inseparability.md)

## The reduction

- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [The two red–green grid structures](grid-gadgets.md)
- [The terminal grid has no good or ugly requests](terminal-grid-requests.md)
- [Crocodile can force one of two grid structures](forcing-a-grid.md)
- [A bound on grid size when no proper shading exists](grid-size-obstruction.md)
- [The two implications of the grid-to-query reduction](reduction-correctness.md)

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §1.1–1.2 (including the remark on simple paths), §§3–14; [full version](https://arxiv.org/abs/1808.07767v2). Lemmas 5.2, 5.6 and 5.7 in the proceedings are Lemmas 5.1, 5.2 and 5.3 in that version.
- F. N. Afrati, [*Determinacy and query rewriting for conjunctive queries and views*](https://doi.org/10.1016/j.tcs.2010.12.031), Theoretical Computer Science 412 (2011), pp. 1005–1021; the single-word case is discussed in §1.1 of the ICDT paper.
