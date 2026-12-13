# Winning Escape characterizes unrestricted non-determinacy

For the game used in the construction, let $Q_0$ be a nonempty finite language and $\mathcal Q$ a finite set of finite languages, all consisting of positive-length words over the same alphabet. Then $\mathcal Q$ does not determine $Q_0$ if and only if Fugitive has a winning strategy in $\mathrm{Escape}(Q_0,\mathcal Q)$. This is unrestricted determinacy: the final graph need not be finite. This is the instance of Lemma 4.2 used in the reduction. The lemma is worded for regular languages, while §4.2 specifies finite languages as game inputs.

## Depends on

- [Determinacy of a query by views](../determinacy-of-a-query-by-views.md)
- [The two-player game of Escape](escape-game.md)

## Proof depends on

- [Red–green counterexamples to determinacy](red-green-counterexamples.md)
- [Path queries and label-preserving maps](path-queries.md)

## Expansion

The proof has two obligations: obtain a red–green counterexample from a winning strategy, and use a given counterexample to choose a reply to every request. For the second direction the full proof extends a label-preserving map into the counterexample at each move and takes unions at limit stages. For the first direction the witness must satisfy every view constraint, not merely avoid a red target path.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Lemma 4.2, p. 15:7, and the unrestricted convention in §3, p. 15:5.
- The authors’ [full version](https://arxiv.org/abs/1808.07767v2), §4.3, “Universality of Escape” (proof of Lemma 4.2).
