# Creation-aware lenses restrict to ordinary well-behaved and total lenses

Results proved for creation-aware lenses transfer to ordinary lenses: removing the placeholder for the missing view keeps the round-trip laws and, where it is assumed, totality on the actual views.

Let $V$ be a set of views, let $\Omega \notin V$ be the missing-view placeholder, and let $C, A \subseteq V$. For every lens $l$ on $V_\Omega$:

1. if $l \in C \overset{\Omega}{\rightleftharpoons} A$, then $l \in C \rightleftharpoons A$ (well behaved in the ordinary sense on $C$ and $A$);
2. if $l \in C \overset{\Omega}{\Leftrightarrow} A$, then $l \in C \Leftrightarrow A$ (total in the ordinary sense on $C$ and $A$).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Creation-aware bidirectional lenses and lens composition](omega-lenses-and-composition.md)

## Proof depends on

None.

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, authors' final version](https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf): Section 3, Lemma 3.20, p. 11.
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", full version with Appendix A, authors' copy of 1 March 2006, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf>, Appendix A, for the proof of Lemma 3.20 (p. 66).
