# Padding completed conflations by original split conflations

Let $\mathcal E$ be a small Quillen exact category. Every conflation in
$\widehat{\mathcal E}$ becomes isomorphic to a conflation from $\mathcal E$
after taking its direct sum with a split conflation from $\mathcal E$.
More precisely, if $X\to Y\to Z$ is the given conflation and $A,B$ in
$\mathcal E$ satisfy $X\oplus i(A),Z\oplus i(B)\in i(\mathcal E)$ up to
isomorphism, one can use the split conflation $A\to A\oplus B\to B$.

## Proof sketch

The padded row has both ends in the essential image of $\mathcal E$. That
image is extension closed inside the full idempotent completion, and its
embedding reflects conflations. So the middle term and the conflation lift
to $\mathcal E$. The chosen extra row uses the ordinary biproduct inclusion
and projection; no splitting of the original conflation is required.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [The inherited exact structure on weak idempotent completion](exact-structure-on-weak-completion.md)

## Proof depends on

- [The exact structure on the idempotent completion](exact-structure-on-idempotent-completion.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Proposition 6.13 and Remark 7.8.
- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Proposition 7.5 and the last paragraph of its proof ([checked author version](https://arxiv.org/abs/2010.11293v1)).
