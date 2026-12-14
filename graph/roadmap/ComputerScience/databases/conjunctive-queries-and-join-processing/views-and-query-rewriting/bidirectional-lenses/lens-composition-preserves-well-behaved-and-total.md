# Composition preserves well-behaved and total lenses

Running two lenses in sequence gives a lens, and the round-trip laws, $\Omega$-conventions, and totality of the parts carry over to the composite.

**Theorem.** Let $V$ be a set of views with missing-view placeholder $\Omega \notin V$, and let $A, B, C \subseteq V$. For [creation-aware lenses and sequential composition](omega-lenses-and-composition.md):

- if $l \in C \overset{\Omega}{\rightleftharpoons} B$ and $k \in B \overset{\Omega}{\rightleftharpoons} A$, then $l; k \in C \overset{\Omega}{\rightleftharpoons} A$, and hence $l; k \in C \rightleftharpoons A$ in the ordinary sense;
- if $l \in C \overset{\Omega}{\Leftrightarrow} B$ and $k \in B \overset{\Omega}{\Leftrightarrow} A$, then $l; k \in C \overset{\Omega}{\Leftrightarrow} A$, and hence $l; k \in C \Leftrightarrow A$ in the ordinary sense.

Well-behavedness of the composite needs only well-behavedness of the parts; the totality statement assumes both parts total.

## Remarks

The source's claims beyond the statement above. Not every useful lens is very well behaved: Foster et al. note (Section 4, p. 12) that their map, flatten, merge, and conditional combinators need not satisfy PutPut, and give explicit counterexamples for map (Section 5, p. 22) and flatten (Section 9, p. 48). They also state, without proof, that all their other combinators are very well behaved whenever their lens arguments are (Section 4, p. 12).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Creation-aware bidirectional lenses and lens composition](omega-lenses-and-composition.md)

## Proof depends on

- [Creation-aware lenses restrict to ordinary well-behaved and total lenses](omega-lenses-restrict-to-ordinary-lenses.md)
- [Composition preserves well-behaved creation-aware lenses](composition-preserves-well-behaved-omega-lenses.md)
- [Composition preserves total creation-aware lenses](composition-preserves-total-omega-lenses.md)

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, authors' final version](https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf): Section 3, "Dealing with Creation" and Lemma 3.20, p. 11; Section 4, "Composition", Lemmas 4.3 and 4.4, pp. 12–13; Section 5, p. 22, and Section 9, p. 48 (PutPut counterexamples for map and flatten). Journal edition: <https://doi.org/10.1145/1232420.1232424>.
