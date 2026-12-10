# Power-law bounds along unbounded sizes

Let $S$ be an unbounded set of positive integers, let $f:S\to\mathbb R$, and let $a,b\in\mathbb R$ with $a<b$. Suppose there is a constant $c>0$ such that $f(n)\ge c n^b$ for every $n\in S$, where the powers use $n$ as a positive real number. Then for every $C>0$ and every $N\in\mathbb N$, there is an $n\in S$ with $n\ge N$ and $f(n)>C n^a$.

In particular, no single constant $C>0$ gives an eventual upper bound $f(n)\le C n^a$ on $S$.

## Remarks

Heilbronn's triangle problem, which remains open (as described in B. Green, "100 open problems" (unpublished list, most recent update December 2025), Problem 77, read 9 December 2026), asks for the order of $\Delta(n)$, the largest possible value, over sets of $n$ points in the unit square, of the smallest area of a triangle with vertices among those points.

The source's claims beyond the statement above. For the logarithmic lower bound of Komlós, Pintz and Szemerédi, Zakharov gives the inequality “$n^{-2}\log n\lesssim\Delta(n)$” (Section 1, equation (1), left inequality). Cohen, Pohoata and Zakharov state: “For any $\varepsilon > 0$, every set of $n$ points in the unit square contains a triangle of area $\Delta \lesssim_{\varepsilon} n^{-7/6+\varepsilon}$.” (Section 1.3, Theorem 1.8.)

## Sources

- János Komlós, János Pintz and Endre Szemerédi, “A lower bound for Heilbronn's problem”, *Journal of the London Mathematical Society* (2) 25 (1982), 13–24, <https://doi.org/10.1112/jlms/s2-25.1.13>, for the logarithmic lower bound.
- Dmitrii Zakharov, “Upper bounds for Heilbronn's triangle problem in higher dimensions”, *Bulletin of the London Mathematical Society* 56 (2024), 1687–1697, <https://doi.org/10.1112/blms.13020>. The quotation of the lower bound is from Section 1, equation (1) of the [author's manuscript, arXiv:2211.15715v4](https://arxiv.org/html/2211.15715v4).
- Alex Cohen, Cosmin Pohoata and Dmitrii Zakharov, “Lower bounds for incidences”, *Inventiones mathematicae* 240 (2025), 1045–1118, Section 1.3, Theorem 1.8, <https://doi.org/10.1007/s00222-025-01331-2>, for the stated upper bound.
- Ben Green, "100 open problems", unpublished list circulated since 2018, most recent update December 2025, <https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf>, Problem 77 and its comments (p. 37), for the status of Heilbronn's triangle problem.
