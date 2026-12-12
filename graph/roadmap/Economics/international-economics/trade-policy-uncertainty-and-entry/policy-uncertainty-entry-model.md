# Handley–Limão model of export entry under trade policy uncertainty

An importing country's consumers spend $E$ on a CES aggregate of differentiated varieties, so a variety $v$ sold at consumer price $p_v$ faces demand $q_v = EP^{\sigma-1}p_v^{-\sigma}$, with $\sigma > 1$ and $P$ the CES price index. Exporters come from a small country: their entry does not affect $E$ or $P$, and their wage is $1$.

- **Firms.** A firm has unit labor cost $c_v$, faces iceberg export costs $d \ge 1$ and an ad valorem tariff factor $\tau \ge 1$ (it receives $p_v/\tau$ per unit), and maximizes operating profit $(p_v/\tau - dc_v)q_v$. It charges $p_v = \tau dc_v\sigma/(\sigma - 1)$ and earns the operating profit $\pi(a, c_v) = a\,c_v^{1-\sigma}$, where $a = (\tau\sigma)^{-\sigma}\bigl((\sigma - 1)P/d\bigr)^{\sigma-1}E$ summarizes market conditions.
- **Entry.** Exporting requires a sunk cost $K > 0$; there are no per-period fixed costs, and an exporter survives each period with probability $\beta \in (0, 1)$. At the start of each period firms observe the state $s$, which determines market conditions $a_s$. The expected value of exporting after entry is $\Pi^e(a_s, c)$ ${}= \pi(a_s, c) + \mathbb E_s\sum_{t \ge 1}\beta^t\pi(a_{s_t}, c)$. If the state is not expected to change, a firm enters if and only if $c \le c_s^D = [a_s/((1 - \beta)K)]^{1/(\sigma-1)}$, the cost at which $\pi(a_s, c)/(1 - \beta) = K$.
- **Policy regime.** The tariff follows a Markov process over three states $m = 0, 1, 2$ with $\tau_0 \le \tau_1 \le \tau_2$: states $0$ and $2$ are absorbing, and from state $1$ the policy changes with probability $\gamma$, moving to the high state $2$ with probability $\lambda_2$ and to the low state $0$ with probability $1 - \lambda_2$. With $E$ and $P$ fixed, each tariff $\tau_m$ gives one value $a_m$.
- **Entry under uncertainty.** A nonexporter chooses between entering now and waiting; its value satisfies the Bellman equation $\Pi(a_s, c) = \max\{\Pi^e(a_s, c) - K$, $\ \beta\mathbb E_s\Pi(a_{s'}, c)\}$, and the entry cutoff $c_s^U$ in state $s$ is the cost at which the two terms are equal.
- **Notation.** $\omega = (\tau_2/\tau_1)^{-\sigma}$ is the ratio of operating profits in the high state to those in the intermediate state, $u(\gamma) = \gamma\lambda_2\beta/(1 - \beta)$ the expected time a firm in the intermediate state spends under the high tariff, and $U(\omega, \gamma)$ ${}= \bigl[(1 + u(\gamma)\omega)/(1 + u(\gamma))\bigr]^{1/(\sigma-1)}$ the *uncertainty factor*.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- K. Handley and N. Limão, "Policy uncertainty, trade, and welfare: theory and evidence for China and the United States", *American Economic Review* 107(9):2731–2783, 2017, <https://doi.org/10.1257/aer.20141419>: Section I.A (demand, supply, pricing and profit (1)), Section I.B (timing, value of exporting (2), deterministic cutoff (3), Bellman equation (4) and cutoff condition (5)), Section I.C (the three-state policy regime and footnote 7) and Section I.D (the small-exporter assumption and the definitions in (6)–(7)). (Read in the published version.)
