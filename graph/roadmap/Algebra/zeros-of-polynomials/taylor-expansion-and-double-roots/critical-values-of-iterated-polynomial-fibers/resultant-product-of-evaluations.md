# The resultant as a product of evaluations at the roots

Let $R$ be an integral domain, and let $g,f\in R[X]$. Suppose $g$ splits over $R$, and let $m$ be a natural number at least the natural degree of $f$. Write $n$ for the natural degree of $g$ (the natural degree of the zero polynomial is zero). With $b$ the leading coefficient of $g$, the resultant with these sizes satisfies

$$\operatorname{Res}_{n,m}(g,f)=b^m\prod_{y\in\operatorname{roots}(g)} f(y),$$

where the product runs over the multiset of roots in $R$, with multiplicity.

## Sources

- Pinned Mathlib: [Polynomial.resultant_eq_prod_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L474 "Polynomial.resultant_eq_prod_eval").
- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §3, (3.1), p. 865, for the case where the second size equals the degree of the second polynomial.
