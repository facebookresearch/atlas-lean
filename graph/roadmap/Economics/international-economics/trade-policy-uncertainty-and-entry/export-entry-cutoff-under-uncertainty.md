# Export entry cutoff under trade policy uncertainty

In the [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md), take the three-state regime with absorbing states $0$ and $2$. Write $\pi_m(c) = \pi(a_m, c) = a_mc^{1-\sigma}$ and $c_m^D = [a_m/((1 - \beta)K)]^{1/(\sigma-1)}$ for $m = 0, 1, 2$; since $a_m$ is proportional to $\tau_m^{-\sigma}$, $a_2/a_1 = \omega$. Say that a firm with cost $c$ *enters* in state $s$ if $\Pi^e(a_s, c) - K \ge \beta\mathbb E_s\Pi(a_{s'}, c)$.

**Theorem.**

1. In state $m \in \{0, 2\}$ a firm enters if and only if $c \le c_m^D$; in state $1$ it enters if and only if $c \le c_1^U$, where

    $$c_1^U = c_1^D\,U(\omega, \gamma).$$

2. If $\tau_2 > \tau_1$ and $u(\gamma) > 0$, then $c_1^U < c_1^D$, and $c_1^U$ is strictly decreasing in $\gamma$.
3. $c_1^U/c_0^D = U(\omega, \gamma)\,(\tau_1/\tau_0)^{-\sigma/(\sigma-1)}$; hence $c_1^U < c_0^D$ when $\tau_2 > \tau_1$ and $u(\gamma) > 0$.


## Depends on

- [Handley–Limão model of export entry under trade policy uncertainty](policy-uncertainty-entry-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for China and the United States", *American Economic Review* 107(9):2731–2783, 2017, <https://doi.org/10.1257/aer.20141419>: Section I.D, the cutoff (6) with the uncertainty factor (7) and the comparative statics after it, and Proposition 1, with its proof in the appendix (equations (34)–(41)). The source writes part 3 as $dc_1^U/d\gamma = dU/d\gamma < 0$; the page states the sign. (Read in the published version.)
