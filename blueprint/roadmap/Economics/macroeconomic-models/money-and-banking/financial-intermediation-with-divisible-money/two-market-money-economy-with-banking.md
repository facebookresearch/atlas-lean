# Two-market money economy with banking

Time is discrete, with a $[0, 1]$ continuum of infinitely lived agents and discount factor $\beta \in (0, 1)$. Each period has two competitive markets in sequence.

**First market.** Each agent is a seller, who can produce but not consume, with probability $n \in (0, 1)$. Otherwise, with probability $1 - n$, the agent is a buyer, who
can consume but not produce.

- A buyer gets $u(q)$ from consuming $q$, with $u' > 0$, $u'' < 0$, $u'(0) = \infty$, $u'(\infty) = 0$ and bounded elasticity $qu'(q)/u(q)$.
- A seller incurs cost $c(q)$, with $c' > 0$ and $c'' \ge 0$.
- Goods trades are anonymous, so goods are paid for with fiat money.
- Before trade, competitive banks take nominal deposits $d$ at rate $i_d$ and make nominal loans $\ell$ at rate $i$, both one-period, to be settled in the second market.

**Second market.** All agents consume $x$ with utility $U(x)$, where $U' > 0$, $U'' \le 0$, $U'(0) = \infty$ and $U'(\infty) = 0$, and produce $h$ at disutility $h$. Loans are repaid and deposits
redeemed here. The per-capita money stock grows at the gross rate $\gamma > 0$, $M = \gamma M_{-1}$, through lump-sum transfers $(\gamma - 1)M_{-1}$: $\tau_1M_{-1}$ at the start of the first market and $\tau_2M_{-1}$ in the second, with $\tau_1 + \tau_2 = \gamma - 1$ and $\tau_1 = (1 - n)\tau_b + n\tau_s$, where buyers receive $\tau_bM_{-1}$ and sellers $\tau_sM_{-1}$. Subscripts $+1$ and $-1$ mark next-period and previous-period values.

**Values.** With $\phi$ the real price of money in the second market and $p$ the nominal price in the first, an agent with money $m$, loans $\ell$ and deposits $d$
entering the second market has, with $V(m)$ the expected value of entering the first market with money $m$,

$$W(m, \ell, d) = \phi\bigl[m + \tau_2M_{-1} - (1+i)\ell + (1+i_d)d\bigr] + \max_{x, m_{+1}}\bigl[U(x) - x - \phi m_{+1} + \beta V_{+1}(m_{+1})\bigr],$$

so $W_m = \phi$, $W_\ell = -\phi(1+i)$, $W_d = \phi(1+i_d)$, $U'(x) = 1$, and $\phi = \beta V'_{+1}(m_{+1})$.

**First-market choices.**

- *Sellers.* A seller chooses $q_s$ with $c'(q_s) = p\phi$, and deposits all money if $i_d > 0$.
- *Buyers.* A buyer chooses $q_b$ and $\ell \le \bar\ell$ subject to $pq_b \le m + \tau_bM_{-1} + \ell$. If the cash constraint binds and the loan limit does not,
  $u'(q_b)/c'(q_s) = 1 + i$.

- *Market clearing.* $(1 - n)q_b = nq_s$ and $(1 - n)\ell = nd$.
- *Free entry.* Banks make zero profits, so $i = i_d$.

**Welfare.** The criterion is $(1 - \beta)W = (1 - n)u(q_b) - nc(q_s) + U(x) - x$. The first best has $U'(x^*) = 1$ and $u'(q^*) = c'\bigl((1 - n)q^*/n\bigr)$, with $q^*$ the buyers'
quantity.

This page records the source's environment and the first-order conditions it derives. The value-function and envelope derivation is taken from the
source as given.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Berentsen, G. Camera and C. Waller, "Money, credit and banking", *Journal of Economic Theory* 135(1):171–195, 2007, <https://doi.org/10.1016/j.jet.2006.03.016>, Sections 2–3, equations (1)–(18) (printed pp.173–179).
