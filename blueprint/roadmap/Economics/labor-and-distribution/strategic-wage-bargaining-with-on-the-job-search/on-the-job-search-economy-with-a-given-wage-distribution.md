
# On-the-job search economy with a given wage distribution

Time is continuous. A unit measure of workers and a measure $v > 0$ of ex ante identical firms are risk-neutral, infinitely lived and discount at rate $r > 0$. Each employee produces output $x$; an unemployed worker gets flow income $z < x$. Matches end exogenously at rate $s > 0$. Every worker, employed or unemployed, contacts a randomly selected firm at rate $\lambda > 0$ and moves when the new job is at least as good (a worker indifferent between two jobs switches); a firm's contact rate does not depend on its wage or size, so hiring has no opportunity cost.

Firm $j \in [0, v]$ pays the wage $W(j)$, and $F(w)$ is the fraction of firms paying at most $w$, with support $[\underline w, \bar w]$. Given $F$, the value $E(w)$ of employment at wage $w$, the value $U$ of unemployment and the value $J(w)$ of a filled job at wage $w$ satisfy

$$rE(w) = w + s\,(U - E(w)) + \lambda \int_{\underline w}^{\bar w} \max\{E(w') - E(w), 0\}\, dF(w'),$$

$$rU = z + \lambda \int_{\underline w}^{\bar w} \max\{E(w') - U, 0\}\, dF(w'),$$

$$rJ(w) = x - w - \bigl(s + \lambda(1 - F(w^-))\bigr) J(w),$$

where $F(w^-)$ is the fraction of firms paying strictly less than $w$.

## Depends on

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- R. Shimer, "On-the-job search and strategic bargaining", *European Economic Review* 50(4):811–830, 2006, <https://doi.org/10.1016/j.euroecorev.2006.01.008>: Section 2.1 (preferences and technology, the Bellman equations (1)–(2) and (4),).
