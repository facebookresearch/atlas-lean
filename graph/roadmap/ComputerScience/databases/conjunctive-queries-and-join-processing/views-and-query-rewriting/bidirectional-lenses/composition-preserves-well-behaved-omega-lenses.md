# Composition preserves well-behaved creation-aware lenses

Let $V$ be a set of views with missing-view placeholder $\Omega \notin V$, and let $A, B, C \subseteq V$. If $l \in C \overset{\Omega}{\rightleftharpoons} B$ and $k \in B \overset{\Omega}{\rightleftharpoons} A$, then the sequential composite $l; k$ satisfies $l; k \in C \overset{\Omega}{\rightleftharpoons} A$: it obeys the four $\Omega$-conventions, maps $C_\Omega$ into $A_\Omega$ and $A_\Omega \times C_\Omega$ into $C_\Omega$, and satisfies both GetPut on $C_\Omega$ and PutGet on $A_\Omega \times C_\Omega$ where $\sqsubseteq$ between an expression and a value means that the expression is undefined or equal to the value.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Creation-aware bidirectional lenses and lens composition](omega-lenses-and-composition.md)

## Proof depends on

None.

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, authors' final version](https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf): Section 4, "Composition", Lemma 4.3, p. 13.
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", full version with Appendix A, authors' copy of 1 March 2006, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf>, Appendix A, for the proof of Lemma 4.3 (pp. 66–67).
