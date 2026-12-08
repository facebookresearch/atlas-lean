# Complete-history interpretation

Let $R$ be a [system of runs](systems-of-runs.md) and let $\pi$ assign a truth value to every ground formula at every point of $R$, as in a [view-based knowledge interpretation](view-based-knowledge-interpretations.md). The *complete-history interpretation* is the view-based knowledge interpretation $(R, \pi, v)$ with $v(p_i, r, t) = h(p_i, r, t)$ for every processor $p_i$ and every point $(r, t)$ of $R$: each processor's view is its local history.

## Depends on

- [Systems of runs](systems-of-runs.md)
- [View-based knowledge interpretations](view-based-knowledge-interpretations.md)

## Sources

- J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", *Journal of the ACM* 37(3):549–587, 1990, doi:[10.1145/79147.79161](https://doi.org/10.1145/79147.79161); read as [arXiv:cs/0006009v1](https://arxiv.org/abs/cs/0006009v1), whose page numbers are used: Section 6, p. 16 (the complete-history interpretation).
