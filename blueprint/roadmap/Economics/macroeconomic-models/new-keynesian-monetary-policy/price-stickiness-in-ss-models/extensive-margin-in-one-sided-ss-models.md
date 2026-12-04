# Extensive margin in one-sided Ss models

Fix a band width $w = S - s > 0$. A firm's state is its price gap $x \in (-w, 0]$. When money rises by $\Delta m \in (0, w]$, each gap falls by $\Delta m$; a firm whose gap would reach $-w$ or below raises its price by $w$, so
its gap becomes $x - \Delta m + w$, and every other firm keeps its price. So the price change of a firm with gap $x$ is $\Delta p(x) = w\,\mathbf 1\{x \le -w + \Delta m\}$. For a distribution $\nu$ of gaps on $(-w, 0]$, the
aggregate price change is $\Delta p(\nu) = \int\Delta p(x)\,\nu(dx)$.

1. *Extensive margin.* $\Delta p(\nu) = w\,\nu\bigl((-w, -w + \Delta m]\bigr)$. If $\nu$ has a density $f$ that is right-continuous at $-w$, then $\Delta p(\nu)/\Delta m \to w\,f(-w^+)$ as $\Delta m \downarrow 0$.
2. *Neutrality under a uniform cross-section* (Caplin–Spulber). If $\nu$ is uniform on $(-w, 0]$, then $\Delta p(\nu) = \Delta m$, and the post-shock distribution of gaps is again uniform on $(-w, 0]$.
3. *Strategic complementarities* (equations (7)–(9)). Suppose the target price moves by $(1-a)\Delta m + a\Delta p$ with $a \in [0, 1)$, and the aggregate response is $\Delta p = w f(-w^+)\bigl[(1-a)\Delta m + a\Delta p\bigr]$. If
     $a w f(-w^+) < 1$, then

    $$\Delta p = \frac{(1-a)\,w f(-w^+)}{1 - a\,w f(-w^+)}\Delta m .$$

4. *Calvo–Ss hybrid* (equations (10)–(15)). Let $\lambda \in (0, 1)$, $\mu > 0$ and $\alpha = \lambda/\mu$. The unique integrable $f_A$ on $[-w, 0]$ with $f_A' = \alpha f_A$ and $\int_{-w}^0f_A = 1$ is

    $$f_A(x) = \frac{\alpha e^{\alpha(x + w)}}{e^{\alpha w} - 1} .$$

     Define the adjustment frequency $A_\lambda = \lambda + (1-\lambda)f_A(-w)\mu$ and the flexibility index $F_\lambda = \lambda + (1-\lambda)f_A(-w)\,w$, the source's first-order expressions (12) and (14). Then

    $$A_\lambda = \lambda\Bigl(1 + \frac{1-\lambda}{e^{\alpha w} - 1}\Bigr),\qquad F_\lambda = \lambda + (1-\lambda)\frac{\alpha w}{e^{\alpha w} - 1},\qquad F_\lambda - A_\lambda = (1-\lambda)\frac{\alpha(w - \mu)}{e^{\alpha w} - 1} .$$

     In particular $\lambda < F_\lambda < 1$, and $F_\lambda > A_\lambda$ if and only if $w > \mu$.

*Proof.*

*Part 1.* $\Delta p(x) = w$ exactly on $(-w, -w + \Delta m]$. For the limit,

$$\nu((-w, -w+\Delta m])/\Delta m = \frac1{\Delta m}\int_{-w}^{-w+\Delta m}f \to f(-w^+)$$

by right-continuity.

*Part 2.*

- *Price level.* By part 1, $\Delta p = w\cdot\Delta m/w = \Delta m$.
- *Invariance.* The post-shock gap is $x \mapsto x - \Delta m$ reduced modulo $w$ into $(-w, 0]$. This is a rotation of the circle of length $w$, which preserves the uniform distribution.

*Part 3.* Solve the linear equation for $\Delta p$; the denominator is positive.

*Part 4.*

- *Density.* Solutions of $f' = \alpha f$ are $Ce^{\alpha x}$, and the normalization fixes $C$.
- *Frequency.* $f_A(-w) = \alpha/(e^{\alpha w} - 1)$ and $\alpha\mu = \lambda$ give $A_\lambda$.
- *Flexibility and the difference.* The flexibility formula is immediate, and the difference follows from $\alpha w - \lambda = \alpha(w - \mu)$.
- *Bounds.* For $z > 0$, $0 < z/(e^z - 1) < 1$, so $\lambda < F_\lambda < \lambda + (1-\lambda) = 1$. $\square$

A numerical check confirms part 2 on a fine uniform grid and the identities of part 4 for $10{,}000$ random parameter draws.

In the source, $x$ is the gap between a firm's price and its target $m_t + S$; firms raise their price by $S - s$ when the gap reaches $s - S$. Section 3 adds Poisson shocks with probability $\lambda$ per period at
which firms adjust regardless of their gap, money grows by $\mu$ per period, and the ODE for $f_A$ is the source's first-order approximation of the ergodic density, taken as given here. Its ergodic
argument that macro and micro flexibility coincide (Property 2), its generalized hazard-function model and intensive–extensive decomposition (Sections 4–5), and its numerical results are not
stated here. The page is read from the article-in-press version, with its page numbers; the final article may differ. The proofs are this page's own.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. J. Caballero and E. M. R. A. Engel, "Price stickiness in Ss models: new interpretations of old results", *Journal of Monetary Economics* 54:100–121, 2007, <https://doi.org/10.1016/j.jmoneco.2007.06.020>; read from the article-in-press version, Section 2, equations (1)–(2) and (7)–(9), and Section 3, equations (10)–(15) (pp.103–110).
