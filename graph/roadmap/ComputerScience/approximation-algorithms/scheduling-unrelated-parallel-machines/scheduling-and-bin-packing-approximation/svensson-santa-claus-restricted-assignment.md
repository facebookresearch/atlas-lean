# Svensson's 33/17 estimation for restricted-assignment makespan

Svensson proved that in the restricted assignment model of makespan scheduling, the configuration LP has integrality gap at most $33/17$, so the optimal makespan can be estimated in polynomial time within $33/17 + \varepsilon$, although the local search behind the bound is not known to run in polynomial time.

**Theorem (Svensson, 2012).** A *restricted assignment instance* consists of finite nonempty sets $M$ of machines and $J$ of jobs, a processing time $p_j > 0$ for each $j \in J$, and a nonempty set $M_j \subseteq M$ of machines allowed for $j$; job $j$ takes time $p_j$ on every $i \in M_j$ and cannot run elsewhere. A schedule assigns each job to an allowed machine; $\mathrm{OPT}$ is the minimum over schedules of the maximum machine load. For $T > 0$ and $i \in M$ let $\mathcal{C}(i, T)$ be the set of $C \subseteq \{ j : i \in M_j \}$ with $\sum_{j \in C} p_j \le T$. The *configuration LP* for $T$ asks for $x_{i,C} \ge 0$ ($i \in M$, $C \in \mathcal{C}(i,T)$) with

$$
\sum_{C \in \mathcal{C}(i,T)} x_{i,C} \le 1 \ \ (i \in M), \qquad \sum_{i \in M} \sum_{C \in \mathcal{C}(i,T),\, C \ni j} x_{i,C} \ge 1 \ \ (j \in J),
$$

and $T^{\ast}$ is the least $T$ for which it is feasible. Then $\mathrm{OPT} \le \frac{33}{17}\, T^{\ast}$; since $T^{\ast} \le \mathrm{OPT}$, the integrality gap of the configuration LP is at most $33/17 \approx 1.9412$. Consequently, for every fixed $\varepsilon > 0$ there is a polynomial-time algorithm that, on instances with rational processing times, outputs a number $V$ with $V \le \mathrm{OPT} \le (33/17 + \varepsilon)\,V$.

## Expansion

The estimation algorithm solves the configuration LP approximately (its dual has a knapsack separation oracle, so the ellipsoid method applies) and outputs the resulting lower bound; all the work is in the integrality gap bound. Fix $T = T^{\ast}$ (normalized to $1$) and call jobs *big* if $p_j > 11/17$ and *small* otherwise. The proof is a local search that maintains a partial schedule of makespan at most $33/17$ and tries to insert one more job by a sequence of moves along an *alternating tree* of blocked machines, in the spirit of Haxell's hypergraph matching argument and the Asadpour–Feige–Saberi analysis of the Santa Claus problem. If the search could get stuck, the tree would yield a feasible solution of the dual of the configuration LP of positive value, contradicting LP feasibility; a potential function over signature vectors shows the search terminates, though only after possibly exponentially many steps.

A formalization needs the configuration LP and its dual, the alternating-tree local search with its invariants, the dual-certificate argument for a stuck search, and the termination proof.

Key unstated prerequisites needed before this node is ready for formalization:

- Configuration LP and its dual; Farkas-type statement that infeasibility of the primal for $T$ is certified by a dual solution of positive value.
- Approximate solvability of the configuration LP to within a factor $1 + \varepsilon$ in polynomial time via the ellipsoid method with a knapsack separation oracle.
- Alternating-tree local search for hypergraph-matching-type problems (Haxell's condition) and its adaptation to big and small jobs with thresholds $11/17$ and $33/17$.
- Termination of the local search via a lexicographically decreasing signature vector.

## Depends on

- [Integrality gaps of linear programming relaxations](../../lp-based-approximation/integrality-gaps-of-linear-programming.md)

## Proof depends on

- [Integrality gaps of linear programming relaxations](../../lp-based-approximation/integrality-gaps-of-linear-programming.md)
- [Linear programs are solvable in polynomial time](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- O. Svensson, "Santa Claus schedules jobs on unrelated machines", SIAM Journal on Computing 41(5) (2012), 1318–1341, [https://doi.org/10.1137/110851201](https://doi.org/10.1137/110851201) (main result, as stated in the abstract: the configuration LP for restricted assignment has integrality gap at most $33/17$, giving a polynomial-time estimate of the optimal makespan within $33/17 + \varepsilon$).
