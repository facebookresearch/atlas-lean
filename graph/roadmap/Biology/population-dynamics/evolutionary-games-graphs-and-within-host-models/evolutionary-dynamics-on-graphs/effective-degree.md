# Simpson degree and effective degree of a weight matrix

**Simpson degree and effective degree of a weight matrix** (Allen, Lippner and Nowak 2019,
Eqs. (1) and (3)). Let $W$ be the weight matrix of a weighted graph on a finite vertex set $V$,
with entries $w_{ij}$. In the source the graph is connected and isothermal:
$w_{ij} = w_{ji} \ge 0$, $w_{ii} = 0$, $\sum_j w_{ij} = 1$ for every vertex $i$, and the edges of
positive weight form a connected graph. The definitions apply to every real matrix, with Lean's
conventions $0^{-1} = 0$ and $x / 0 = 0$: a vertex whose weights all vanish has $\kappa_i = 0$, and
$\tilde\kappa = 0$ when $\sum_i \tau_i \kappa_i^{-1} = 0$; neither case arises in the source's
setting. The results about the definitions state their hypotheses. The page [Simpson degree and
effective degree of an isothermal
graph](evolutionary-games-on-isothermal-graphs/simpson-degree-and-effective-degree.md) states the
definitions in the source's setting, with the source's claims about them.

* The **Simpson degree** of a vertex $i$ is $\kappa_i = \bigl(\sum_j w_{ij}^2\bigr)^{-1}$
  (`simpsonDegree`).
* The **coalescence times** $\tau_{ij}$ solve $\tau_{ii} = 0$ and
  $\tau_{ij} = 1 + \tfrac12 \sum_k (w_{ik} \tau_{jk} + w_{jk} \tau_{ik})$ for $i \ne j$
  (`IsCoalescenceTime`, the source's Eq. (16)). `coalescenceTime` is the solution when these
  equations have exactly one, as they have on a connected isothermal graph
  (`coalescenceTime_spec`), and $0$ otherwise.
* The **remeeting time** of a vertex $i$ is $\tau_i = 1 + \sum_j w_{ij} \tau_{ij}$
  (`remeetingTime`, the source's Eq. (18)).
* The **effective degree** is the $\tau$-weighted harmonic average of the Simpson degrees,
  $\tilde\kappa = \bigl(\sum_i \tau_i\bigr) / \sum_i \tau_i \kappa_i^{-1}$.

In the source, $\tau_{ij}$ is the expected time until two random walks started at $i$ and $j$
meet, where in each step one of the two walks, chosen with probability $\tfrac12$, moves from its
vertex $u$ to a vertex $v$ with probability $w_{uv}$, and $\tau_i$ is the expected remeeting time
of two such walks started at $i$; the source computes both from the equations above, which define
them here.

## Sources

- B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs", Nat. Commun. 10 (2019) 5107, Eqs. (1), (3), (16) and (18).
