# Composition preserves well-behaved and total lenses

Running two lenses in sequence gives a lens, and the round-trip laws and totality of the parts carry over to the
composite.

Let $l;k$ be the [composite](composition-of-lenses.md) of lenses $l$ and $k$ over $V_\Omega$, and let
$C \overset{\Omega}{\rightleftharpoons} A$ and $C \overset{\Omega}{\Leftrightarrow} A$ be the well-behaved and the total
[lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md).

**Theorem.** For all $A, B, C \subseteq V$:

- if $l \in C \overset{\Omega}{\rightleftharpoons} B$ and $k \in B \overset{\Omega}{\rightleftharpoons} A$, then
  $l;k \in C \overset{\Omega}{\rightleftharpoons} A$;
- if $l \in C \overset{\Omega}{\Leftrightarrow} B$ and $k \in B \overset{\Omega}{\Leftrightarrow} A$, then
  $l;k \in C \overset{\Omega}{\Leftrightarrow} A$.

Since every lens in $C \overset{\Omega}{\rightleftharpoons} A$ is also in $C \rightleftharpoons A$, and every lens in
$C \overset{\Omega}{\Leftrightarrow} A$ is in $C \Leftrightarrow A$, the composite is well behaved (respectively total)
in the ordinary sense. Well-behavedness of the composite needs only well-behavedness of the parts; totality needs
totality of both.

## Remarks

The source's claims beyond the statement above. "Indeed, nearly all of the lenses we define are very well behaved (if
their lens arguments are), the only exceptions being map, flatten, merge, and conditionals" (Section 4, p. 12 of the authors' final version).
"Another point to note about map is that it does not obey the PutPut law." (Section 5, p. 22 there). "One final point about
flatten is that it does not obey PutPut." (Section 9, p. 48 there).

## Depends on

- [Composition of lenses](composition-of-lenses.md)
- [Lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md)
- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Proof depends on

- [Lenses respecting the missing-view placeholder are well behaved and total on the views](placeholder-respecting-lenses-are-well-behaved-and-total.md)
- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Sources

- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, <https://doi.org/10.1145/1232420.1232424>; authors' final version, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf>, Section 4, Lemma 4.3 (well-behavedness) and Lemma 4.4 (totality) (p. 13 of the authors' final version), and Lemma 3.20 (p. 11 there).
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", full version with Appendix A, authors' copy of 1 March 2006, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf>, the proofs of Lemmas 4.3 and 4.4 in Appendix A (pp. 66–67), which check the laws, the type conditions and totality but not conventions 1–4 for the composite.
