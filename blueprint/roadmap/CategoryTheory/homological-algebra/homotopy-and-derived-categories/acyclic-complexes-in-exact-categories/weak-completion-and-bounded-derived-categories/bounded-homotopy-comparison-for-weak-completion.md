# Weak completion preserves the bounded homotopy category

For a small Quillen exact category $\mathcal E$, the inclusion
$i:\mathcal E\to\widehat{\mathcal E}$ induces an equivalence of triangulated
categories $K^b(i):K^b(\mathcal E)\to K^b(\widehat{\mathcal E})$. Here $K^b$
uses bounded cochain complexes and chain maps modulo homotopy.

## Proof sketch

Full faithfulness before homotopy implies full faithfulness afterward, since
both maps and homotopies between original complexes are componentwise maps
between original objects. For a bounded completed complex $X$ choose
$A_n\in\mathcal E$ with $X^n\oplus i(A_n)$ in the essential image. Only a
finite set of $A_n$ is necessary. Add the contractible two-term disk on each
$i(A_n)$ in degrees $n,n+1$, with identity differential. The padded term in
degree $n$ is $X^n\oplus i(A_n)\oplus i(A_{n-1})$, so it is in the image.
Fullness and faithfulness lift the padded differentials and their square-zero
identities. Adding the disks does not change the homotopy class of the
complex. The inclusion preserves mapping cones and shifts.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)
- [Cochain complexes](../../../complexes-and-homology/cochain-complex.md)
- [Homotopy equivalence of homological complexes](../../chain-homotopy-equivalence.md)
- [Derived categories of an exact category](../derived-categories-of-exact-categories.md)
- [Weak idempotent completion of an additive category](weak-idempotent-completion-of-additive-categories.md)

## Sources

- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); Theorem 7.3 and Remark 2.18 for the complements ([checked author version](https://arxiv.org/abs/2010.11293v1)).
- R. Henrard and A.-C. Van Roosmalen, *Derived categories of (one-sided) exact categories and their localizations*, [arXiv:1903.12647v3](https://arxiv.org/abs/1903.12647v3), proof of Theorem A.16, bounded homotopy comparison.
