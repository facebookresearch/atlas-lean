# Export entry cutoff under trade policy uncertainty

In the [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md), take the three-state regime with absorbing states $0$ and $2$. Write $\pi_m(c) = \pi(a_m, c) = a_mc^{1-\sigma}$ and $c_m^D = [a_m/((1 - \beta)K)]^{1/(\sigma-1)}$ for $m = 0, 1, 2$; since $a_m$ is proportional to $\tau_m^{-\sigma}$, $a_2/a_1 = \omega$. Say that a firm with cost $c$ *enters* in state $s$ if $\Pi^e(a_s, c) - K \ge \beta\mathbb E_s\Pi(a_{s'}, c)$.

**Theorem.**

1. For every $c > 0$ the Bellman equation has exactly one solution $(\Pi(a_0, c), \Pi(a_1, c), \Pi(a_2, c))$.
2. In state $m \in \{0, 2\}$ a firm enters if and only if $c \le c_m^D$; in state $1$ it enters if and only if $c \le c_1^U$, where

    $$c_1^U = c_1^D\,U(\omega, \gamma).$$

3. If $\tau_2 > \tau_1$ and $u(\gamma) > 0$, then $c_1^U < c_1^D$, and $c_1^U$ is strictly decreasing in $\gamma$.
4. $c_1^U/c_0^D = U(\omega, \gamma)\,(\tau_1/\tau_0)^{-\sigma/(\sigma-1)}$; hence $c_1^U < c_0^D$ when $\tau_2 > \tau_1$ and $u(\gamma) > 0$.

**Proof.** *A scalar equation.* For $0 \le \delta < 1$ and real $X, b$, the equation $V = \max\{X, b + \delta V\}$ has exactly one solution, and it equals $X$ if and only if $(1 - \delta)X \ge b$. Indeed, if $(1 - \delta)X \ge b$, then $V = X$ solves it; if $(1 - \delta)X < b$, then $V = b/(1 - \delta) > X$ solves it. Conversely, a solution with $V > X$ has $V = b + \delta V$, so $V = b/(1 - \delta)$ and $(1 - \delta)X < b$; and a solution with $V = X$ has $X \ge b + \delta X$.

*Values of exporting.* By the Markov property, $\Pi^e(a_m, c) = \pi_m(c)/(1 - \beta)$ for $m = 0, 2$, and

$$\Pi^e(a_1, c) = \pi_1(c) + \beta[(1 - \gamma)\Pi^e(a_1, c) + \gamma\lambda_2\Pi^e(a_2, c) + \gamma(1 - \lambda_2)\Pi^e(a_0, c)],$$

so with $\delta = \beta(1 - \gamma)$

$$(1 - \delta)\Pi^e(a_1, c) = \pi_1(c) + \frac{\beta\gamma\lambda_2\pi_2(c) + \beta\gamma(1 - \lambda_2)\pi_0(c)}{1 - \beta}.$$

*Parts 1 and 2 for $m = 0, 2$.* An absorbing state gives $\Pi(a_m, c) = \max\{\pi_m(c)/(1 - \beta) - K, \beta\Pi(a_m, c)\}$, the scalar equation with $\delta = \beta$ and $b = 0$; its unique solution is $\Pi(a_m, c) = \max\{\pi_m(c)/(1 - \beta) - K, 0\}$, and the firm enters exactly when $\pi_m(c) \ge (1 - \beta)K$, that is $c \le c_m^D$.

*Parts 1 and 2 for state $1$.* Given $\Pi(a_0, c)$ and $\Pi(a_2, c)$, the equation for $\Pi(a_1, c)$ is the scalar equation with $X = \Pi^e(a_1, c) - K$, $\delta = \beta(1 - \gamma)$ and $b = \beta\gamma[\lambda_2\Pi(a_2, c) + (1 - \lambda_2)\Pi(a_0, c)]$, so it has exactly one solution, which proves part 1. The firm enters exactly when $(1 - \delta)X \ge b$. Using

$$\pi_m/(1 - \beta) - \max\{\pi_m/(1 - \beta) - K, 0\} = \min\{K, \pi_m/(1 - \beta)\}$$

and $1 - \delta = (1 - \beta) + \beta\gamma$, this inequality is $h(c) \ge 0$ with

$$h(c) = \pi_1(c) + \beta\gamma\lambda_2\min\Bigl\{K, \frac{\pi_2(c)}{1 - \beta}\Bigr\} + \beta\gamma(1 - \lambda_2)\min\Bigl\{K, \frac{\pi_0(c)}{1 - \beta}\Bigr\} - (1 - \beta)K - \beta\gamma K.$$

Each $\pi_m$ is continuous and strictly decreasing, so $h$ is continuous and strictly decreasing in $c$. Let $\bar c = c_1^DU(\omega, \gamma)$. Since $\omega \le 1$, $\omega \le (1 + u(\gamma)\omega)/(1 + u(\gamma)) \le 1$, so $c_2^D = c_1^D\omega^{1/(\sigma-1)} \le \bar c \le c_1^D \le c_0^D$ (the last because $a_0 \ge a_1$). On $[c_2^D, c_0^D]$ we have $\pi_2/(1 - \beta) \le K \le \pi_0/(1 - \beta)$, so there, with $u = u(\gamma) = \beta\gamma\lambda_2/(1 - \beta)$,

$$h(c) = \pi_1(c)\bigl(1 + u\omega\bigr) - (1 - \beta)K(1 + u),$$

which vanishes at $c = \bar c$ by the definitions of $c_1^D$ and $U$. Since $h$ is strictly decreasing, $h(c) \ge 0$ if and only if $c \le \bar c$, which proves part 2 with $c_1^U = \bar c$.

*Part 3.* $U < 1$ if and only if $u(1 - \omega) > 0$, which holds when $u > 0$ and $\omega < 1$, that is $\tau_2 > \tau_1$. Moreover

$$\frac{d}{du}\ln U = \frac{1}{\sigma-1}\bigl[\frac{\omega}{1 + u\omega} - \frac{1}{1 + u}\bigr] = \frac{\omega - 1}{(\sigma - 1)(1 + u\omega)(1 + u)} < 0$$

when $\omega < 1$, and $du/d\gamma = \lambda_2\beta/(1 - \beta) > 0$ when $u(\gamma) > 0$ (which needs $\lambda_2 > 0$). So $c_1^U = c_1^DU$ is strictly decreasing in $\gamma$, as $c_1^D$ does not depend on $\gamma$.

*Part 4.*

$$c_1^D/c_0^D = (a_1/a_0)^{1/(\sigma-1)} = (\tau_1/\tau_0)^{-\sigma/(\sigma-1)} \le 1,$$

and $c_1^U = c_1^DU$; with $U < 1$ from part 3 this gives $c_1^U < c_0^D$.

## Depends on

- [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for China and the United States", *American Economic Review* 107(9):2731–2783, 2017, <https://doi.org/10.1257/aer.20141419>: Section I.D, the cutoff (6) with the uncertainty factor (7) and the comparative statics after it, and Proposition 1, with its proof in the appendix (equations (34)–(41)). For the three-state regime with absorbing extreme states the page solves the Bellman equation directly, in place of the source's Lemma 1 (a monotone fixed-point argument for any regime with uncertainty persistence), which is not stated here. The source writes part 3 as $dc_1^U/d\gamma = dU/d\gamma < 0$; the page states the sign. (Read in the published version.)
