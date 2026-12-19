# Multiple roots are the roots shared with the derivative

Let $R$ be a commutative ring, let $p\in R[X]$ be a nonzero polynomial with formal derivative $p'$, and let $t\in R$. Write $\operatorname{mult}_t(p)$ for the root multiplicity of $t$ in $p$, the largest $k\ge0$ such that $(X-t)^k$ divides $p$. Then $\operatorname{mult}_t(p)>1$ if and only if $p(t)=0$ and $p'(t)=0$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.one_lt_rootMultiplicity_iff_isRoot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L134 "Polynomial.one_lt_rootMultiplicity_iff_isRoot").
- Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, second edition, Cambridge University Press, read in the author's Version 2 PDF (copyright 2008), <https://shoup.net/ntb/ntb-v2.pdf>: Exercise 16.20, printed p. 446, with root multiplicity as defined after Exercise 7.18.
