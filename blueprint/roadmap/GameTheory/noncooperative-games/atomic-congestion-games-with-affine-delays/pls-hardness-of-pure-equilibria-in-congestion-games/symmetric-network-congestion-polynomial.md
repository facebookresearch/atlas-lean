# Symmetric network congestion games admit polynomial-time pure equilibria

In a symmetric network congestion game, where all $k$ players choose paths between a common source $s$ and sink $t$ of a directed graph and every edge has a nondecreasing delay function, a pure Nash equilibrium can be computed in polynomial time by computing a minimum-cost integral flow of value $k$ in the graph obtained by replacing each edge $e$ by $k$ parallel unit-capacity edges with costs $d_e(1), d_e(2), \dots, d_e(k)$, the marginal increments of Rosenthal's potential. The page assumes nonnegative delays.

## Depends on

- [Congestion game](../../potential-games/congestion-game.md)
- [Rosenthal's potential](../../potential-games/potential.md)
- [Pure Nash equilibrium](../../potential-games/is-pure-nash.md)

## Proof depends on

- [Rosenthal's theorem](../../potential-games/is-exact-potential-potential.md)

## Remarks

**The source's version.** Fabrikant, Papadimitriou and Talwar define a congestion game with "the delay function $d$ mapping $E \times \{1, \dots, n\}$ to the integers. $d_e(j)$ is nondecreasing in $j$." (Section 2, "Definitions and notation"). Their Theorem 2 reads: "There is a polynomial algorithm for finding a pure Nash equilibrium in symmetric network congestion games." Its proof: "The algorithm computes the optimum of $\varphi(s)$; since the optimum is also a local optimum, the resulting state $\hat s$ is a pure Nash equilibrium. The algorithm is a reduction to mincost flow. Given the network $N = (V,E,a,b)$ and the delay functions $d_e$, we replace in $N$ each edge $e$ with $n$ parallel edges between the same nodes, each with capacity $1$, and with costs $d_e(1), \dots, d_e(n)$. It is easy to see that any (integer) mincost flow in the new network is a state of the game that minimizes $\varphi(s)$." (Section 3, "The Algorithm"), where $\varphi(s) = \sum_e \sum_{j=1}^{f_s(e)} d_e(j)$, with $f_s(e)$ the number of players using $e$ in the state $s$, is the potential of their proof of Rosenthal's theorem, their Theorem 1. The source states this without a sign condition; the statement above assumes nonnegative delays.

## Sources

- A. Fabrikant, C. Papadimitriou, K. Talwar, "The Complexity of Pure Nash Equilibria", Proceedings of the 36th ACM Symposium on Theory of Computing (STOC 2004), Section 2, "Definitions and notation", and Section 3, Theorem 2 with its proof.
