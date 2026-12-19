# Long-horizon limit of the interbank lending equilibrium

Consider the [interbank lending game](interbank-lending-game-and-the-systemic-event.md) with $a \ge 0$, $q > 0$, $q^2 \le \epsilon$, terminal value $c = 0$ and $N \ge 1$, and the closed-loop function $\eta = \eta^{(T)}$ and the open-loop function $\varphi = \varphi^{(T)}$ of the [mean-field game](interbank-lending-closed-loop-nash-equilibrium.md) on the horizon $T$, given by the [explicit solutions of the Riccati equations](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md).

**Theorem.** For every fixed $t$, $\eta^{(T)}_t \to \bar\eta$ and $\varphi^{(T)}_t \to \bar\varphi$ as $T \to \infty$, with the constants below; hence the effective lending rate $a + q + (1 - 1/N)\eta_t$ converges to the constant $a + q + (1 - 1/N)\bar\eta$, and likewise for $\varphi$.

$$
\bar\eta = \frac{\epsilon - q^2}{a + q + \sqrt{(a + q)^2 + (1 - 1/N^2)(\epsilon - q^2)}}, \qquad \bar\varphi = \frac{\epsilon - q^2}{a + (1 - \frac{1}{2N}) q + \sqrt{(a + (1 - \frac{1}{2N}) q)^2 + (1 - 1/N)(\epsilon - q^2)}} .
$$


## Depends on

- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md): the solutions and their explicit form.
- [Mean-field game of interbank lending and systemic risk](interbank-lending-closed-loop-nash-equilibrium.md): the functions $\eta$ and $\varphi$ and the effective lending rate.
- [Interbank lending closed-loop Nash equilibrium](interbank-lending-closed-loop-nash-equilibrium.md)
- [Interbank lending open-loop Nash equilibrium](interbank-lending-open-loop-nash-equilibrium.md)

## Proof depends on

- The explicit solution comes from the Riccati page, linked under Depends on.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 4, item 5, the limit of $\eta_t$ as $T \to \infty$ (stated there for $c = 0$ in the form $(\epsilon - q^2)/(-\delta^-)$) and the constant effective rate (4.2), for both equilibria.
