# Fundamental theorem of asset pricing in nondominated discrete-time models

In a [nondominated discrete-time market](nondominated-discrete-time-market.md) with model set $\mathcal P$, stock prices $S$, statically traded options $g^1, \dots, g^e$ and consistent martingale measures $\mathcal Q$, the following are equivalent:

1. $\mathrm{NA}(\mathcal P)$ holds;
2. for every $P \in \mathcal P$ there is $Q \in \mathcal Q$ with $P \ll Q$;
3. $\mathcal P$ and $\mathcal Q$ have the same polar sets.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](nondominated-discrete-time-market.md)

## Proof depends on

- [Fundamental theorems and superhedging duality with a weight function](main-theorems-with-a-weight-function.md)
- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)

## Proof

Take $\varphi = 1 + |g^1| + \cdots + |g^e|$ in the theorem with a weight function. Its first part gives that 1 implies 2, since $\mathcal Q_\varphi \subseteq \mathcal Q$. If 2 holds, every $\mathcal Q$-polar set is $\mathcal P$-polar, and every $\mathcal P$-polar set is $\mathcal Q$-polar because each $Q \in \mathcal Q$ is absolutely continuous with respect to some $P \in \mathcal P$; this is 3. If 3 holds and $H \bullet S_T + h g \ge 0$ $\mathcal P$-q.s., the same holds $Q$-a.s. for every $Q \in \mathcal Q$; under $Q$ the gains process $H \bullet S$ is a local martingale with integrable negative part at $T$, hence a martingale, and $E_Q[g^i] = 0$, so $E_Q[H \bullet S_T + h g] = 0$ and $H \bullet S_T + h g = 0$ $Q$-a.s. for every $Q$, hence $\mathcal P$-q.s. by 3; this is 1. The source records this derivation in its Remark 5.2 and refers to the proof of its Theorem 4.5 for the last step.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.2, "First Fundamental Theorem", proved in Sections 3–5 (Theorems 3.1, 4.5 and 5.1).
