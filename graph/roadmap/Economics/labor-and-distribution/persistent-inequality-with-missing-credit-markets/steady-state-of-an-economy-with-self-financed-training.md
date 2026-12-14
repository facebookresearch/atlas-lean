
# Steady state of an economy where parents finance their children's training

A continuum of dynasties $i \in [0, 1]$ lives in discrete time; each generation consumes a single good with one-period utility $u$, increasing, smooth and strictly concave, and a dynasty values a consumption stream $(c_s)_{s \ge t}$ by $\sum_{s \ge t} \delta^{s - t} u(c_s)$, with $\delta \in (0, 1)$. Each person has a profession in a set $H$ (the source's leading case, assumed here, is a compact subset of Euclidean space); a population distribution is a measure $\lambda$ on $H$. The technology is a convex cone $T$, closed in the product of the weak topology on measures and the usual topology on the good, of triples $(\lambda, c, \lambda')$: current population distribution, net output of the good, and supply of trained professionals for the next period; at least one profession requires no training.

Given wages $w(h)$ and training costs $x(h)$ (the good is the numeraire), firms choose $(\lambda, c, \lambda') \in T$ to maximize $c + x\lambda' - w\lambda$. A dynasty with current profession $h_t$ chooses professions and consumption to maximize $\sum_{s \ge t} \delta^s u(c_s)$ subject to $w_s(h_s) = c_s + x_s(h_{s+1})$ for every $s \ge t$: parents pay for their children's training and cannot borrow against the children's earnings. An *equilibrium* from an initial distribution is a sequence $(\lambda_t, c_t, w_t, x_t)$ in which firms maximize profit at each date, dynasties optimize, aggregate consumption equals the sum of individual consumption, and $\lambda_t$ is the distribution of individual professions at each date. A *steady state* is a tuple $(\lambda, c, w, x)$ such that some equilibrium has $(\lambda_t, c_t, w_t, x_t) = (\lambda, c, w, x)$ for all $t$. Two professions $h, h'$ are *distinct* in a steady state when $x(h) \ne x(h')$. A profession $h$ is *dominated* in a steady state if some profession $g$ has $x(g) \le x(h)$ and $w(g) \ge w(h)$, with at least one of these inequalities strict.

## Depends on

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- D. Mookherjee and D. Ray, "Persistent inequality", *Review of Economic Studies* 70(2):369–393, 2003, <https://doi.org/10.1111/1467-937X.00248>: Section 2 (agents and professions, technology, prices and behaviour (2)–(5), equilibrium (6)–(7), steady state) and the definition of distinct professions at the start of Section 3.1.
