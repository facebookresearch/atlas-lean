# Power-law bounds along unbounded sizes

Let $S$ be an unbounded set of positive integers, let $f:S\to\mathbb R$, and let $a,b\in\mathbb R$ with $a<b$. Suppose there is a constant $c>0$ such that $f(n)\ge c n^b$ for every $n\in S$, where the powers use $n$ as a positive real number. Then for every $C>0$ and every $N\in\mathbb N$, there is an $n\in S$ with $n\ge N$ and $f(n)>C n^a$.

In particular, no single constant $C>0$ gives an eventual upper bound $f(n)\le C n^a$ on $S$.

## Expansion

Statement prerequisites:

- [Real powers](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

Proof prerequisites:

- [Real powers of positive bases are positive](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-pos-of-pos.md)

## Remarks

Because $b-a>0$, $x^{b-a}$ tends to infinity as $x$ tends to infinity. Since $S$ is unbounded, choose an $n\in S$ with $n\ge N$ and $n^{b-a}>C/c$. The positive factor $n^a$ satisfies $n^{b-a}=n^b/n^a$, so $f(n)\ge c n^b>C n^a$.

The source's claims beyond the statement above. For the logarithmic lower bound of Komlós, Pintz and Szemerédi, Zakharov gives the inequality “$n^{-2}\log n\lesssim\Delta(n)$” (Section 1, equation (1), left inequality). Cohen, Pohoata and Zakharov state: “For any $\varepsilon > 0$, every set of $n$ points in the unit square contains a triangle of area $\Delta \lesssim_{\varepsilon} n^{-7/6+\varepsilon}$.” (Section 1.3, Theorem 1.8.)

## Sources

- The mathlib Community, [*mathlib4*, `tendsto_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L30-L39), for the growth of a positive power.
- The mathlib Community, [*mathlib4*, `Real.rpow_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L262-L263), for the quotient of two powers with the same positive base.
- János Komlós, János Pintz and Endre Szemerédi, “A lower bound for Heilbronn's problem”, *Journal of the London Mathematical Society* (2) 25 (1982), 13–24, <https://doi.org/10.1112/jlms/s2-25.1.13>, for the logarithmic lower bound.
- Dmitrii Zakharov, “Upper bounds for Heilbronn's triangle problem in higher dimensions”, *Bulletin of the London Mathematical Society* 56 (2024), 1687–1697, <https://doi.org/10.1112/blms.13020>. The quotation of the lower bound is from Section 1, equation (1) of the [author's manuscript, arXiv:2211.15715v4](https://arxiv.org/html/2211.15715v4).
- Alex Cohen, Cosmin Pohoata and Dmitrii Zakharov, “Lower bounds for incidences”, *Inventiones mathematicae* 240 (2025), 1045–1118, Section 1.3, Theorem 1.8, <https://doi.org/10.1007/s00222-025-01331-2>, for the stated upper bound.
