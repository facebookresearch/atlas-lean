# Flexibility exceeds adjustment frequency under increasing hazards

Let $f_A$ be a probability density on $\mathbb R$, the cross-section of price imbalances $x$ (a firm's price minus its target), and let $\Lambda : \mathbb R \to [0, 1]$ be an adjustment hazard:
a firm with imbalance $x$ adjusts with probability $\Lambda(x)$ and then changes its price by $-x$. A monetary shock $\Delta m$ lowers every imbalance by $\Delta m$, so the average
price response on impact is the source's (16),

$$\Delta p(\Delta m) = -\int(x - \Delta m)\Lambda(x - \Delta m)f_A(x)\,dx .$$

Let $F = \Delta p'(0)$ be the flexibility index, $A = \int\Lambda f_A$ the adjustment frequency and $E = \int x\Lambda'(x)f_A(x)\,dx$ the extensive margin.

1. *Decomposition* (equations (17)–(18)). If $\Lambda$ is continuously differentiable and $\sup_x|x\Lambda'(x)| < \infty$, then $\Delta p$ is differentiable at $0$ and $F = A + E$.
2. *Calvo* (Property 4). If $\Lambda$ is constant, then $E = 0$ and $F = A$.
3. *Increasing hazard* (Property 5). If moreover $\Lambda' \le 0$ on $(-\infty, 0)$ and $\Lambda' \ge 0$ on $(0, \infty)$, with $x\Lambda'(x) > 0$ on a set of positive $f_A$-measure, then $E > 0$ and $F > A$.
4. *Two-sided Ss* (equation (20)). If $\Lambda = 1$ outside $[L, U]$ and $\Lambda = 0$ on $[L, U]$, with $L < 0 < U$, $f_A$ continuous at $L$ and $U$, and $\int|x|f_A < \infty$, then $\Delta p$ is
    differentiable at $0$ and, with $F_A$ the distribution function of $f_A$,

    $$F = F_A(L) + \bigl(1 - F_A(U)\bigr) + |L|f_A(L) + Uf_A(U),$$

    where the first two terms are $A$ and the last two are the extensive margin.

*Proof.*

- *Part 1.* Put $g(y) = y\Lambda(y)$, so $\Delta p(\Delta m) = -\int g(x - \Delta m)f_A(x)\,dx$ and $g' = \Lambda + y\Lambda'$ is continuous and bounded. By the mean value theorem the difference
    quotients $-(g(x - h) - g(x))/h$ are bounded by $\sup|g'|$ and converge to $g'(x)$, so dominated convergence gives $F = \int g'f_A = A + E$.

- *Part 2.* $\Lambda' = 0$.
- *Part 3.* The sign conditions give $x\Lambda'(x) \ge 0$ for all $x$, with strict inequality on a set of positive $f_A$-measure, so $E > 0$.
- *Part 4.* For $|\Delta m|$ small, $L + \Delta m < 0 < U + \Delta m$, and

    $$\Delta p(\Delta m) = -\int_{x < L + \Delta m}(x - \Delta m)f_A(x)\,dx - \int_{x > U + \Delta m}(x - \Delta m)f_A(x)\,dx .$$

    By the fundamental theorem of calculus at the continuity points $L$ and $U$, the derivative of the first term at $0$ is $-Lf_A(L) + F_A(L)$ and that of the second is $Uf_A(U) + 1 - F_A(U)$. $\square$

The source states these results in its Section 4 for the ergodic cross-section of a generalized Ss model with aggregate and idiosyncratic shocks and random
adjustment costs, from which it derives the increasing hazard property; this page takes the density and the hazard as given and makes the regularity
explicit. The source's version for discontinuous hazards in general, its conditional impulse responses, its strategic-complementarity extension and its
rule of thumb are not stated here.

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- R. J. Caballero and E. M. R. A. Engel, "Price stickiness in Ss models: new interpretations of old results", *Journal of Monetary Economics* 54:100–121, 2007, <https://doi.org/10.1016/j.jmoneco.2007.06.020>; read from the article-in-press version, Section 4, equations (16)–(20), Properties 4–5 and footnote 8 (pp.112–114).
