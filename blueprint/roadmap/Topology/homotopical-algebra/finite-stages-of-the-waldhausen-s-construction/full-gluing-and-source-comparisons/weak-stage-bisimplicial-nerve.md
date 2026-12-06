# The bisimplicial nerve of weak equivalences of S-stages

Let $S_\bullet$ be either convention of simplicial S-stages of a small full
Waldhausen category, with exact simplex operators that preserve the
constant-zero stage. Restrict each operator to the subcategories $wS_n$
of stage weak equivalences. The **bisimplicial nerve of stage weak
equivalences** $NwS_\bullet$ has $(n,q)$-simplices

$$(NwS_\bullet)_{n,q}=N_q(wS_n)=\operatorname{Fun}([q],wS_n)_{\mathrm{ob}}.$$

Thus a simplex is a string of $q$ composable stage weak equivalences. The
first simplicial direction applies the stage restriction functors to the
string; the second is the ordinary nerve. Its distinguished vertex is the
constant-zero stage in bidegree $(0,0)$, with its iterated degeneracies in
all bidegrees. Write $|wS_\bullet|=B(NwS_\bullet)$, pointed by that vertex.
For several S-directions the same formula uses the nerve of the weak category
at each tuple of S-degrees and total realization in all indices.

## Depends on

- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)
- [Simplicial Waldhausen categories and exact functors](simplicial-waldhausen-categories.md)
- [Nerve of a category](../../../simplicial-homotopy-theory/nerve-of-category.md)
- [Geometric realization of a bisimplicial set](bisimplicial-realization.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [§1.3, pp. 329–330, weak stage categories, realization and iteration](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV Definition 3.1.4, nerve; IV Definition 8.3.1 and Remarks 8.3.2 and 8.5.5, realization and iteration](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
