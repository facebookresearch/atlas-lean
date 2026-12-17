# Riccati equations of the interbank lending game have explicit solutions

Consider the [interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md), with $a \ge 0$, $q > 0$, $\epsilon > 0$, terminal value $c > 0$ and $q^2 \le \epsilon$, and $N \ge 1$ banks.

**Theorem.** Each of the following terminal value problems has a continuously differentiable solution on $(-\infty, T]$, given explicitly by the source's (3.23)–(3.25) (for equation 2 with the replacements of its Section 3.4; for equation 3 in the limit $N \to \infty$):

1. $\dot\eta_t = 2(a + q)\eta_t + (1 - 1/N^2)\eta_t^2 - (\epsilon - q^2)$, $\eta_T = c$ (the case $A = a + q$, $B = 1 - 1/N^2$, $C = \epsilon - q^2$);
2. $\dot\varphi_t$ $= 2(a + (1 - \frac{1}{2N})q)\varphi_t + (1 - 1/N)\varphi_t^2$ $- (\epsilon - q^2)$, $\varphi_T = c$ (the case $A = a + (1 - \frac{1}{2N})q$, $B = 1 - 1/N$, $C = \epsilon - q^2$).
3. $\dot\eta_t = 2(a + q)\eta_t + \eta_t^2 - (\epsilon - q^2)$, $\eta_T = c$, the equation of the mean-field limit (the case $A = a + q$, $B = 1$, $C = \epsilon - q^2$).

All three are of the form $\dot y_t = B y_t^2 + 2 A y_t - C$, $y_T = c$, with $A > 0$ (as $q > 0$ and $a \ge 0$), $0 \le B \le 1$, $C = \epsilon - q^2 \ge 0$ and $c > 0$.


## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the parameters $a, q, \epsilon, c$ and $N$.

## Proof depends on

- None beyond the linked prerequisites and the cited source.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 3.1, the Riccati equation (3.14) for the open-loop equilibrium, and Section 3.2, equation (3.22) with its explicit solution (3.23)–(3.25) and the remark that the solution is well defined for every $t \le T$; Section 3.3, equation (3.31), the same equation as (3.22); and the remark after (4.1) that the solution of (3.14) is obtained by the corresponding replacements.; and Section 5, the mean-field equation (5.8), whose solution the source gives by (3.23) in the limit $N \to \infty$.
