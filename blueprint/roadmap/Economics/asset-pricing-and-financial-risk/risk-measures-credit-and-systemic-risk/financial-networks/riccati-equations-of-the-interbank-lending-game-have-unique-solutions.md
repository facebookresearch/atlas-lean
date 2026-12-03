# Riccati equations of the interbank lending game have explicit solutions

Consider the [interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md), with $a \ge 0$, $q > 0$, $\epsilon > 0$, terminal value $c \ge 0$ and $q^2 \le \epsilon$, and $N \ge 1$ banks.

**Theorem.** Each of the following terminal value problems has a continuously differentiable solution on $(-\infty, T]$, given explicitly in the proof:

1. $\dot\eta_t = 2(a + q)\eta_t + (1 - 1/N^2)\eta_t^2 - (\epsilon - q^2)$, $\eta_T = c$ (the case $A = a + q$, $B = 1 - 1/N^2$, $C = \epsilon - q^2$);
2. $\dot\varphi_t$ $= 2(a + (1 - \frac{1}{2N})q)\varphi_t + (1 - 1/N)\varphi_t^2$ $- (\epsilon - q^2)$, $\varphi_T = c$ (the case $A = a + (1 - \frac{1}{2N})q$, $B = 1 - 1/N$, $C = \epsilon - q^2$).
3. $\dot\eta_t = 2(a + q)\eta_t + \eta_t^2 - (\epsilon - q^2)$, $\eta_T = c$, the equation of the mean-field limit (the case $A = a + q$, $B = 1$, $C = \epsilon - q^2$).

All three are of the form $\dot y_t = B y_t^2 + 2 A y_t - C$, $y_T = c$, with $A > 0$ (as $q > 0$ and $a \ge 0$), $0 \le B \le 1$, $C = \epsilon - q^2 \ge 0$ and $c \ge 0$.

*Proof.* Let $A > 0$, $B \ge 0$, $C \ge 0$ and $c \ge 0$.

- If $B = 0$, then $y_t = \frac{C}{2A} + \big( c - \frac{C}{2A} \big) e^{2A(t - T)}$ solves the linear equation $\dot y = 2Ay - C$ with $y_T = c$.
- If $B > 0$, put $\sqrt R = \sqrt{A^2 + BC} > 0$ and $r_\pm = (-A \pm \sqrt R)/B$, the roots of $B y^2 + 2Ay - C$, so that $B y^2 + 2Ay - C = B(y - r_+)(y - r_-)$, $r_- < 0 \le r_+$ and $B(r_+ - r_-) = 2\sqrt R$. Since $c \ge 0 > r_-$, $\kappa = (c - r_+)/(c - r_-)$ is defined and $\kappa < 1$. Put $h_t = \kappa e^{2\sqrt R (t - T)}$. For $t \le T$, $h_t \le \max(\kappa, 0) < 1$, so

$$
y_t = \frac{r_+ - r_- h_t}{1 - h_t}
$$

is defined and continuously differentiable on $(-\infty, T]$. Then $y_t - r_+ = (r_+ - r_-) h_t / (1 - h_t)$ and $y_t - r_- = (r_+ - r_-)/(1 - h_t)$, and with $\dot h_t = 2\sqrt R \, h_t$,

$$
\dot y_t = \frac{(r_+ - r_-) \, 2\sqrt R \, h_t}{(1 - h_t)^2} = \frac{B (r_+ - r_-)^2 h_t}{(1 - h_t)^2} = B (y_t - r_+)(y_t - r_-) .
$$

At $t = T$, $h_T = \kappa$, $1 - \kappa = (r_+ - r_-)/(c - r_-)$ and $r_+ - r_- \kappa = c (r_+ - r_-)/(c - r_-)$, so $y_T = c$.

The three equations of the theorem satisfy these hypotheses. $\square$

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the parameters $a, q, \epsilon, c$ and $N$.

## Proof depends on

- The page checks every step.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 3.1, the Riccati equation (3.14) for the open-loop equilibrium, and Section 3.2, equation (3.22) with its explicit solution (3.23)–(3.25) and the remark that the solution is well defined for every $t \le T$; Section 3.3, equation (3.31), the same equation as (3.22); and the remark after (4.1) that the solution of (3.14) is obtained by the corresponding replacements.; and Section 5, the mean-field equation (5.8), whose solution the source gives by (3.23) in the limit $N \to \infty$.
