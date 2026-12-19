# Lenses respecting the missing-view placeholder are well behaved and total on the views

Results proved for lenses that respect the placeholder transfer to ordinary lenses: forgetting $\Omega$ loses neither the round-trip laws nor totality on the actual views.

For every lens $l$ over $V_\Omega$ and all sets of views $C, A \subseteq V$:

1. if $l \in C \overset{\Omega}{\rightleftharpoons} A$, then $l \in C \rightleftharpoons A$;
2. if $l \in C \overset{\Omega}{\Leftrightarrow} A$, then $l \in C \Leftrightarrow A$.

Here $C \rightleftharpoons A$ and $C \Leftrightarrow A$ are the well-behaved and the total lenses from $C$ to $A$, with
$V_\Omega$ as the set of views.

## Depends on

- [Lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md)
- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Proof depends on

None.

## Sources

- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, <https://doi.org/10.1145/1232420.1232424>; authors' final version, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf>, Lemma 3.20 (p. 11 of the authors' final version).
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", full version with Appendix A, authors' copy of 1 March 2006, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf>, the proof of Lemma 3.20 in Appendix A (p. 66).
