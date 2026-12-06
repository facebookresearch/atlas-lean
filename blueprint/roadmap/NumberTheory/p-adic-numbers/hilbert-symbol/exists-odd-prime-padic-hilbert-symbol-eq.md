# Hilbert reciprocity gives an odd prime where the Hilbert symbol is $-1$

Let $a$ and $b$ be
nonzero rational numbers with $b > 0$, and suppose that the $2$-adic Hilbert symbol of their images
in $\mathbb{Q}_2$ is $(a, b)_2 = -1$. Then there is an odd prime $\ell$ such that the $\ell$-adic
Hilbert symbol of their images in $\mathbb{Q}_\ell$ is $(a, b)_\ell = -1$.

The proof: $(a, b)_\infty = 1$ since $b > 0$ (`realHilbertSymbol.eq_neg_one_iff_both_neg`), so
Hilbert's product formula (`Rat.hilbertSymbol_product_formula`) gives $\prod_p (a, b)_p = 1$. If
$(a, b)_\ell \ne -1$, hence $(a, b)_\ell = 1$, at every odd prime $\ell$, the product would be
$(a, b)_2 = -1$.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, <https://doi.org/10.4007/annals.2016.183.1.2>, proof of Proposition 16(a), read in the accepted version arXiv:1011.3424v2, pp. 14–15: "we have, by Observation 5, $(2p, q)_2 = -1$. By Hilbert reciprocity, there must also be an odd prime $l$ such that $(2p, q)_l = -1$", where $p, q$ are squarefree positive integers. Here $a$ and $b$ stand for $2p$ and $q$; the statement needs only $b > 0$.
