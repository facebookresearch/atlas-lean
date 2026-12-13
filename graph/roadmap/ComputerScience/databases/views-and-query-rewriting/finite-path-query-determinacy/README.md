# Finite path query determinacy

Głuch, Marcinkowski and Ostropolski-Nalewaja state in Theorem 1.1 that, given a finite alphabet $\Sigma$, a finite set of finite regular path queries $\mathcal Q$ over $\Sigma$ and a further such query $Q_0$, no algorithm decides whether $\mathcal Q$ [determines](../determinacy-of-a-query-by-views.md) $Q_0$. They state this for two different questions: agreement on every view must imply agreement on $Q_0$ for every pair of structures, or only for pairs of finite structures. In both questions “finite regular path query” refers to the language of the query, not to the size of a structure.

The authors note that their constructed graphs are acyclic and give the same statement for simple-path and all-paths semantics. The finite languages use union and concatenation without Kleene star, placing this case inside positive first-order queries. The stated result would strengthen [undecidability for arbitrary regular path queries](../determinacy-of-regular-path-queries-is-undecidable.md). By contrast, Afrati's decidability result applies when the target and every view are single-word queries.

## The decision problem

- [Regular path queries and finite path languages](path-queries.md)

## Counterexamples as a game

- [Red and green copies of a path query](red-green-requests.md)
- [Red–green counterexamples to determinacy](red-green-counterexamples.md)
- [The two-player game of Escape](escape-game.md)
- [Winning Escape characterizes unrestricted non-determinacy](escape-and-determinacy.md)

## The source of undecidability

- [The empty-tape outputs 1 and 0 are recursively inseparable](machine-output-inseparability.md)
- [Proper shadings of square grids](grid-shadings.md)
- [Finite shadability and absence of any shading are recursively inseparable](tiling-inseparability.md)

## The proposed reduction

For a finite-palette instance $I$ and the output $(\mathcal Q,Q_0)=R(I)$ of their [grid-to-query map](grid-to-query-map.md), the authors state in Lemma 5.7(i) that a proper shading of some finite square implies that $\mathcal Q$ does not finitely determine $Q_0$. Section 14 proposes copying the shades to the [marked grid](grid-gadgets.md). A witness for this implication must give two finite structures that agree on every view but differ on the target.

The paper's proposed proof of Theorem 1.1 would use a decider to separate the [two shading classes](tiling-inseparability.md). That route requires both a finite witness for the first class and unrestricted determinacy for the second. The marked-grid argument does not establish the former, and the printed map does not establish the latter. Theorem 1.1 and Lemma 5.7(i) are therefore recorded here as attributed statements, not as settled results.

- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [The two red–green grid structures](grid-gadgets.md)
- [Crocodile can force one of two grid structures](forcing-a-grid.md)
- [A bound on grid size when no proper shading exists](grid-size-obstruction.md)

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §1.1–1.2 (including the remark on simple paths), §§3–14; [full version](https://arxiv.org/abs/1808.07767v2). Lemmas 5.2, 5.6 and 5.7 in the proceedings are Lemmas 5.1, 5.2 and 5.3 in that version.
- F. N. Afrati, [*Determinacy and query rewriting for conjunctive queries and views*](https://doi.org/10.1016/j.tcs.2010.12.031), Theoretical Computer Science 412 (2011), pp. 1005–1021; the single-word case is discussed in §1.1 of the ICDT paper.
