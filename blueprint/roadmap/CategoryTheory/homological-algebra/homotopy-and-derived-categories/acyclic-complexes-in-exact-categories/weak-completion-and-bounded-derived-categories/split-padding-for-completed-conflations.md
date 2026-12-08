# Padding completed conflations by original split conflations

Let $\mathcal E$ be a small Quillen exact category. For each conflation
$C$ in $\widehat{\mathcal E}$ there exists a split conflation $C'$ in
$\mathcal E$ such that $C\oplus i(C')$ is isomorphic in
$\widehat{\mathcal E}$ to the image of a conflation in $\mathcal E$.

## Proof sketch

Proposition 7.5 first chooses a complementary row that completes $C$ to
an original conflation. It adds degenerate split conflations using
complements of the three terms of the complementary row, so that row too
belongs to $\mathcal E$. It then pulls the resulting deflation back along
the endomorphism that is the identity on the original right term and zero
on its complement. The pullback row is the direct sum of $C$ with split
conflations from $\mathcal E$.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [The inherited exact structure on weak idempotent completion](exact-structure-on-weak-completion.md)

## Sources

- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Theorem 7.3 identifies the completion, and Proposition 7.5 and its proof give the split padding ([checked author version](https://arxiv.org/pdf/2010.11293v1), pp. 19–20).
