# The inherited exact structure on weak idempotent completion

Let $\mathcal E$ be a small Quillen exact category. Its ordinary weak
idempotent completion $\widehat{\mathcal E}$ is an extension-closed full
subcategory of $\mathcal E^{\natural}$. It is exact for the inherited
conflations, and the fully faithful embedding $i:\mathcal E\to\widehat{\mathcal E}$
preserves and reflects conflations. In particular the conflations of
$\widehat{\mathcal E}$ are exactly the pairs isomorphic there to summands of
conflations from $\mathcal E$.

## Proof sketch

Given a conflation $X\to Y\to Z$ between objects of the completion, choose
complements $A,B$ in $\mathcal E$ of $X,Z$. Add the split conflation
$A\to A\oplus B\to B$. The enlarged conflation in $\mathcal E^{\natural}$ has
both endpoints in the essential image of $\mathcal E$, so its middle object
is in the image too. Thus $Y\oplus j(A\oplus B)$ is in the image and $Y$ lies
in the weak completion. Extension closure gives the inherited two-sided
exact structure. The padded conflation is isomorphic to an original one,
by reflection in the full idempotent completion. This realizes each weak
completion conflation as a summand with both rows in the weak completion;
the converse uses the definition of the exact structure upstairs.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [Weak idempotent completion of an additive category](weak-idempotent-completion-of-additive-categories.md)
- [The exact structure on the idempotent completion](exact-structure-on-idempotent-completion.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Proposition 6.13, Remark 7.8 and Lemma 10.20.
- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Theorem 7.3 and Proposition 7.5, specialized to two-sided exact categories ([checked author version](https://arxiv.org/abs/2010.11293v1)).
