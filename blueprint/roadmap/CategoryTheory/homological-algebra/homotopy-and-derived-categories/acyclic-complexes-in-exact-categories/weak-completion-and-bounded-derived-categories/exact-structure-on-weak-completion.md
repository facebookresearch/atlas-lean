# The inherited exact structure on weak idempotent completion

Let $\mathcal E$ be a small Quillen exact category. Its ordinary weak
idempotent completion $\widehat{\mathcal E}$ is a Quillen exact category.
Its conflations are precisely the pairs isomorphic in $\widehat{\mathcal E}$
to direct summands of conflations from $\mathcal E$. The canonical functor
$i:\mathcal E\to\widehat{\mathcal E}$ is fully faithful, preserves and
reflects conflations, and has extension-closed essential image in
$\widehat{\mathcal E}$.

## Proof sketch

Full faithfulness comes from the full-subcategory construction. Bühler's
Remark 7.8 gives the summand exact structure and preservation and reflection
of conflations. For extension closure, use the implication (1) to (9) of
Henrard–Van Roosmalen Theorem 1.1: a Quillen exact category satisfies axiom
R3. Their proof starts with a conflation in $\widehat{\mathcal E}$ whose
outer terms lie in the essential image of $\mathcal E$. It adds a
complementary row, uses R3 to recognize a padded deflation in $\mathcal E$,
and pulls it back along the inclusion of the original right term. The
embedding preserves this pullback, so its middle object is isomorphic to an
object of $\mathcal E$.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [Weak idempotent completion of an additive category](weak-idempotent-completion-of-additive-categories.md)
- [The exact structure on the idempotent completion](exact-structure-on-idempotent-completion.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Remark 7.8 for the exact structure and exactness/reflection ([checked author version](https://arxiv.org/pdf/0811.1480v2), p. 25).
- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); §2.4, Remark 2.6(1) and Theorem 1.1, equivalence of (1) and (9), especially its forward implication in §6.1 ([checked author version](https://arxiv.org/pdf/2010.11293v1), pp. 2–3, 6–7 and 17).
