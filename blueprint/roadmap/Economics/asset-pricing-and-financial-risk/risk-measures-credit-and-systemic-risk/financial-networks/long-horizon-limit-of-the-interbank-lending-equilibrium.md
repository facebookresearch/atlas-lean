# Long-horizon limit of the interbank lending equilibrium

Consider the [interbank lending game](interbank-lending-game-and-the-systemic-event.md) with $a \ge 0$, $q > 0$, $q^2 \le \epsilon$, terminal value $c = 0$ and $N \ge 1$, and the closed-loop function $\eta = \eta^{(T)}$ and the open-loop function $\varphi = \varphi^{(T)}$ of the [mean-field game](mean-field-game-of-interbank-lending-and-systemic-risk.md) on the horizon $T$, given by the [explicit solutions of the Riccati equations](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md).

**Theorem.** For every fixed $t$, $\eta^{(T)}_t \to \bar\eta$ and $\varphi^{(T)}_t \to \bar\varphi$ as $T \to \infty$, with the constants below; hence the effective lending rate $a + q + (1 - 1/N)\eta_t$ converges to the constant $a + q + (1 - 1/N)\bar\eta$, and likewise for $\varphi$.

$$
\bar\eta = \frac{\epsilon - q^2}{a + q + \sqrt{(a + q)^2 + (1 - 1/N^2)(\epsilon - q^2)}}, \qquad \bar\varphi = \frac{\epsilon - q^2}{a + (1 - \frac{1}{2N}) q + \sqrt{(a + (1 - \frac{1}{2N}) q)^2 + (1 - 1/N)(\epsilon - q^2)}} .
$$

*Proof.* Each of $\eta^{(T)}$ and $\varphi^{(T)}$ is the solution of $\dot y_t = B y_t^2 + 2 A y_t - C$ with $y_T = c$ given on the Riccati page, with $A = a + q$, $B = 1 - 1/N^2$, $C = \epsilon - q^2$ for $\eta$, and $A = a + (1 - \frac{1}{2N}) q$, $B = 1 - 1/N$, $C = \epsilon - q^2$ for $\varphi$. If $B = 0$, $y^{(T)}_t = \frac{C}{2A} + (c - \frac{C}{2A}) e^{2A(t - T)}$ $\to \frac{C}{2A}$. If $B > 0$, the explicit solution is $y^{(T)}_t = (r_+ - r_- h_t)/(1 - h_t)$ with $h_t = \kappa e^{2\sqrt R (t - T)}$, $R = A^2 + BC > 0$ and $\kappa = (c - r_+)/(c - r_-) < 1$, a constant independent of $T$. Then $|h_t| \le |\kappa| e^{-2\sqrt R (T - t)} \to 0$ uniformly for $T - t \ge s$ as $s \to \infty$, so $y^{(T)}_t \to r_+ = (-A + \sqrt R)/B$. Multiplying numerator and denominator by $A + \sqrt R$ gives $r_+ = (R - A^2)/(B(A + \sqrt R)) = C/(A + \sqrt R)$. In both cases the limit is $C / (A + \sqrt{A^2 + BC})$, which is $\bar\eta$ and $\bar\varphi$ for the two parameter choices. $\square$

## Depends on

- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md): the solutions and their explicit form.
- [Mean-field game of interbank lending and systemic risk](mean-field-game-of-interbank-lending-and-systemic-risk.md): the functions $\eta$ and $\varphi$ and the effective lending rate.

## Proof depends on

- The explicit solution comes from the Riccati page, linked under Depends on; the remaining steps are checked on the page.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 4, item 5, the limit of $\eta_t$ as $T \to \infty$ (stated there for $c = 0$ in the form $(\epsilon - q^2)/(-\delta^-)$) and the constant effective rate (4.2), for both equilibria.
