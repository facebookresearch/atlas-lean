# Acyclic thick closures correspond under weak completion

Let $\mathcal E$ be a small Quillen exact category. In
$K^b(\widehat{\mathcal E})$, the thick closure of the image of the bounded
acyclic complexes of $\mathcal E$ under $K^b(i)$ is exactly
$\operatorname{Ac}^b(\widehat{\mathcal E})$. A thick subcategory here is a full
triangulated subcategory closed under isomorphisms and direct summands.

## Proof sketch

The target weak completion is weakly idempotent complete, so its bounded
acyclic subcategory is thick. It contains the image because $i$ is exact.
Conversely, a three-term completed conflation is a direct summand of the
image of an original conflation, by split padding. Thus its cochain complex
and its shifts are in the proposed thick closure. For any bounded acyclic
complex $X$, truncate at degree $n$ with $Z^nX$ as the top term and with
incoming map $X^{n-1}\to Z^nX$. Between successive such truncations, the
cone is homotopy equivalent to the three-term conflation
$Z^nX\to X^n\to Z^{n+1}X$, up to shift: cancel the identity blocks in the
cone in degrees below the cutoff. The finite tower starts at zero and ends
at $X$. The triangle for each successive map puts $X$ in the thick closure.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [Acyclic complexes in an exact category](../acyclic-cochain-complex.md)
- [Derived categories of an exact category](../derived-categories-of-exact-categories.md)
- [The inherited exact structure on weak idempotent completion](exact-structure-on-weak-completion.md)

## Proof depends on

- [Thickness of acyclic complexes with boundedness conditions](../thickness-of-bounded-acyclic-complexes.md)
- [Padding completed conflations by original split conflations](split-padding-for-completed-conflations.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Definition 10.1 and Proposition 10.14.
- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Theorem 7.3 and Proposition 7.5 ([checked author version](https://arxiv.org/abs/2010.11293v1)).
- R. Henrard and A.-C. Van Roosmalen, *Derived categories of (one-sided) exact categories and their localizations*, [arXiv:1903.12647v3](https://arxiv.org/abs/1903.12647v3), proof of Theorem A.16, comparison of acyclic thick closures.
