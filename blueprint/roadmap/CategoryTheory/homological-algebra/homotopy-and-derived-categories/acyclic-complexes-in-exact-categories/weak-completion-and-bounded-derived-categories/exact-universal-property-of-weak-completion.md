# The exact universal property of weak idempotent completion

Let $\mathcal E$ be a small Quillen exact category and let $\mathcal W$ be a
weakly idempotent complete Quillen exact category. The inclusion
$i:\mathcal E\to\widehat{\mathcal E}$ of the ordinary exact weak completion
induces an equivalence of categories by restriction:

$$i^*:\operatorname{Fun}_{\mathrm{ex}}(\widehat{\mathcal E},\mathcal W)
\longrightarrow \operatorname{Fun}_{\mathrm{ex}}(\mathcal E,\mathcal W).$$

The arrows in these functor categories are natural transformations. Thus an
exact functor extends up to specified natural isomorphism, and a natural
transformation out of its restriction extends uniquely once the extension
and that isomorphism are specified.

## Proof sketch

Extend an exact $F:\mathcal E\to\mathcal W$ first to the full additive
idempotent completions. The resulting functor preserves conflations, since
they are summands of original conflations. The image of an object specified
by $(A,1-sr)$ lies in the essential image of $\mathcal W$: $F(r)$ is split and
has a kernel in $\mathcal W$. Restrict the extended source and corestrict the
target, using reflection of conflations. To extend a transformation between
restrictions, use the inclusion and projection of each $X$ as a retract of
some $j(A)$: its component at $X$ is the given component at $A$ composed with
the images of those two maps. Naturality for arrows in the full subcategory
follows by inserting the same retract maps. Naturality with the projection
and inclusion also forces this formula, proving full faithfulness.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [Weak idempotent completeness](../weak-idempotent-completeness.md)
- [Weak idempotent completion of an additive category](weak-idempotent-completion-of-additive-categories.md)
- [The inherited exact structure on weak idempotent completion](exact-structure-on-weak-completion.md)

## Proof depends on

- [The exact structure on the idempotent completion](exact-structure-on-idempotent-completion.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Proposition 6.10, Proposition 6.13 and Remark 7.8.
- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Theorem 7.3, 2-universality specialized to exact categories ([checked author version](https://arxiv.org/abs/2010.11293v1)).
