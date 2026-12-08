# Weak idempotent completion of an additive category

For a small additive category $\mathcal A$, its **weak idempotent completion**
$\widehat{\mathcal A}$ is the full replete subcategory of the additive
idempotent completion $\mathcal A^{\natural}$ on objects $X$ for which
$X\oplus j(B)\cong j(A)$ for objects $A,B$ of $\mathcal A$, where
$j(A)=(A,1_A)$. Equivalently the objects are, up to isomorphism,
$(A,1-sr)$ for $r:A\to B$ and $s:B\to A$ with $rs=1_B$. Full means that
the arrows are the same as in $\mathcal A^{\natural}$; replete means
closed under isomorphism there.

## Proof sketch

A complementary idempotent $1-sr$ gives the stated direct sum with $j(B)$;
conversely a sum decomposition of $j(A)$ gives an actual retraction between
objects from $\mathcal A$. This full additive subcategory is weakly
idempotent complete: if $X\cong Y\oplus K$ is a split decomposition in
$\mathcal A^{\natural}$ with $X,Y$ in the subcategory, choose complements
$U,V$ from $\mathcal A$ with $X\oplus j(U)$ and $Y\oplus j(V)$ in the image.
Then $K\oplus(Y\oplus j(V))\oplus j(U)\cong (X\oplus j(U))\oplus j(V)$
is in the image, showing that $K$ belongs too. Any weakly idempotent complete
full replete additive subcategory containing $j(\mathcal A)$ must contain
these kernels of retractions. Thus this is the smallest such subcategory.

## Depends on

- [Weak idempotent completeness](../weak-idempotent-completeness.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); §6.3–6.4 for the ambient idempotent completion and Remark 7.8 for the weak-completion universal property ([checked author version](https://arxiv.org/pdf/0811.1480v2), pp. 20 and 25).
- R. Henrard and A.-C. Van Roosmalen, *On the obscure axiom for one-sided exact categories*, Journal of Pure and Applied Algebra 228 (2024), 107635 — [published article](https://doi.org/10.1016/j.jpaa.2024.107635); §2.4 and Remark 2.18 for the kernels of retractions and the complement description ([checked author version](https://arxiv.org/pdf/2010.11293v1), p. 7). The idempotent $1-sr$ is the projection onto that kernel.
- R. Henrard and A.-C. Van Roosmalen, *Derived categories of (one-sided) exact categories and their localizations*, [arXiv:1903.12647v3](https://arxiv.org/abs/1903.12647v3), Definition A.9 and Proposition A.11, for the same complementary-idempotent model.
