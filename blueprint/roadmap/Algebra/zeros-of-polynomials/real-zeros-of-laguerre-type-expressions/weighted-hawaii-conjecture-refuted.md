# The Hawaii conjecture for G1 is false

Resolved false: `p(x) = (x² + 4)(x + 4)(x - 1)` has degree 4, simple real zeros `-4` and `1`, and at
most two non-real zeros, while `G₁ = 3(p′)² - 4 p p″ = 3(x - 6)²(3x + 2)²` has four real zeros
counted with multiplicity, so the conjecture fails for `p`.

## Remarks

- For every real $a \notin \{-1, 0, 1\}$, $p(x) = (x^2 + a^2)(x + a^2)(x - 1)$ has the distinct real zeros $-a^2$ and $1$ and the non-real zeros $\pm ia$, and $\frac{4}{3} H_{3/4}[p] = [(a-1)x - a(a+1)]^2\,[(a+1)x + a(a-1)]^2$, where $H_\kappa[p] = \kappa (p')^2 - p\,p''$. As $G_1 = 4 H_{3/4}[p]$ in degree $4$, $G_1$ has four real zeros counted with multiplicity, against two non-real zeros of $p$ (Katkova, Tyaglov and Vishnyakova, Theorem C, (2.1), and its proof in Section 3, (3.15)–(3.17); $H_\kappa$ is their (1.2)).
- For every $n \ge 5$, $p(x) = (x - 1)^n + (x + 1)^n$ is a counterexample of degree $n$: it has $2\lfloor n/2 \rfloor$ non-real zeros, while $H_{(n-1)/n}[p] = -4n(n-1)(x-1)^{n-2}(x+1)^{n-2}$, so $G_1 = n\,H_{(n-1)/n}[p]$ has $2n - 4$ real zeros counted with multiplicity (Katkova, Tyaglov and Vishnyakova, Proposition 2.1, (2.2), and its proof in Section 3, (3.18)–(3.20)).

## Sources

- B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J. 1 (2015), arXiv:1503.05295, Conjecture 11; O. Katkova, M. Tyaglov and A. Vishnyakova, Some generalizations of the Hawaii conjecture and beyond, Complex Anal. Oper. Theory 19 (2025), DOI 10.1007/s11785-025-01664-z, arXiv:2406.00686, Conjecture 1.4 (B. Shapiro); resolution: M. Tyaglov and M. J. Atia, On the number of non-real zeroes of a homogeneous differential polynomial and a generalisation of the Laguerre inequalities, J. Math. Anal. Appl. 494 (2021), no. 2, 124652, DOI 10.1016/j.jmaa.2020.124652, the count of four real zeros (Katkova–Tyaglov–Vishnyakova, Theorem C, for their quartic (2.1) with `a = 2`); and Katkova–Tyaglov–Vishnyakova, §3, (3.16), the factorisation, as `G₁ = 4 H_{3/4}[p]` with `H_κ[p] = κ(p′)² - p p″` (1.2).
