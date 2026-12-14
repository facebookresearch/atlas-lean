# Composition preserves well-behaved and total lenses

Running two lenses in sequence gives a lens, and the round-trip laws and totality of the parts carry over to the
composite.

Let $l;k$ be the [composite](composition-of-lenses.md) of lenses $l$ and $k$ over $V_\Omega$, and let
$C \overset{\Omega}{\rightleftharpoons} A$ and $C \overset{\Omega}{\Leftrightarrow} A$ be the well-behaved and the total
[lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md).

**Theorem.** For all $A, B, C \subseteq V$:

- if $l \in C \overset{\Omega}{\rightleftharpoons} B$ and $k \in B \overset{\Omega}{\rightleftharpoons} A$, then
  $l;k \in C \overset{\Omega}{\rightleftharpoons} A$, and in particular $l;k \in C \rightleftharpoons A$;
- if $l \in C \overset{\Omega}{\Leftrightarrow} B$ and $k \in B \overset{\Omega}{\Leftrightarrow} A$, then
  $l;k \in C \overset{\Omega}{\Leftrightarrow} A$, and in particular $l;k \in C \Leftrightarrow A$.

## Depends on

- [Composition of lenses](composition-of-lenses.md)
- [Lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md)
- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Proof depends on

- [Lenses respecting the missing-view placeholder are well behaved and total on the views](placeholder-respecting-lenses-are-well-behaved-and-total.md)
- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Sources

- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, <https://doi.org/10.1145/1232420.1232424>; authors' final version, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf>, Section 4, Lemma 4.3 (well-behavedness) and Lemma 4.4 (totality) (p. 13 of the authors' final version), and Lemma 3.20 (p. 11 there).
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", full version with Appendix A, authors' copy of 1 March 2006, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf>, the proofs of Lemmas 4.3 and 4.4 in Appendix A (pp. 66–67).
