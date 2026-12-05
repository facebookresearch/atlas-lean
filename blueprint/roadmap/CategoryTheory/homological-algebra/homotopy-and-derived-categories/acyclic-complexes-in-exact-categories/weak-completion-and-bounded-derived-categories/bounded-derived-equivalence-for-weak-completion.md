# Weak completion preserves the bounded derived category

For every small Quillen exact category $\mathcal E$, the canonical functor
induced by the ordinary exact weak completion embedding
$i:\mathcal E\to\widehat{\mathcal E}$ is a triangle equivalence:

$$D^b(i):D^b(\mathcal E)\xrightarrow{\ \sim\ }D^b(\widehat{\mathcal E}).$$

## Proof sketch

The exact embedding induces the functor between the Verdier quotients.
Passing from the bounded acyclic subcategory in the source to its thick
closure does not change the quotient: a triangulated functor killing the
acyclic complexes kills their isomorphic copies, shifts, cones and direct
summands. Under the bounded homotopy equivalence, this thick closure is
exactly the bounded acyclic subcategory of the weak completion. The universal
properties therefore identify the two quotients, with forward functor the
one induced by $i$.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [Derived categories of an exact category](../derived-categories-of-exact-categories.md)
- [The inherited exact structure on weak idempotent completion](exact-structure-on-weak-completion.md)

## Proof depends on

- [Weak completion preserves the bounded homotopy category](bounded-homotopy-comparison-for-weak-completion.md)
- [Acyclic thick closures correspond under weak completion](acyclic-thick-closure-under-weak-completion.md)

## Sources

- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Theorem 7.3, bounded derived equivalence ([checked author version](https://arxiv.org/abs/2010.11293v1)).
- R. Henrard and A.-C. Van Roosmalen, *Derived categories of (one-sided) exact categories and their localizations*, [arXiv:1903.12647v3](https://arxiv.org/abs/1903.12647v3), Theorem A.16 and its proof.
