# Shmoys–Tardos approximation for the generalized assignment problem

Shmoys and Tardos showed that whenever the linear relaxation of the generalized assignment problem has a solution of cost $C$ meeting machine loads $T$, an integral assignment of cost at most $C$ whose loads exceed $T$ by at most one job size can be found in polynomial time.

**Theorem (Shmoys and Tardos, 1993).** Let $M$ be a nonempty finite set of machines and $J$ a finite set of jobs, with real processing times $p_{ij} \ge 0$, real costs $c_{ij} \ge 0$ for $i \in M$, $j \in J$, and real load bounds $T_i \ge 0$ for $i \in M$. Suppose $x \in \mathbb{R}^{M \times J}$ satisfies

- $x_{ij} \ge 0$, and $x_{ij} = 0$ whenever $p_{ij} > T_i$;
- $\sum_{i \in M} x_{ij} = 1$ for every job $j$;
- $\sum_{j \in J} p_{ij}\, x_{ij} \le T_i$ for every machine $i$;

let $C = \sum_{i, j} c_{ij} x_{ij}$, and for each machine $i$ let $p^{\max}_i = \max\bigl(\{0\} \cup \{p_{ij} : x_{ij} > 0\}\bigr)$, which is $0$ for a machine that receives no fractional job (and for every machine when $J = \emptyset$), and satisfies $p^{\max}_i \le T_i$. Then:

1. (Rounding) There is an assignment $\sigma \colon J \to M$ with $x_{\sigma(j) j} > 0$ for every job $j$, total cost $\sum_{j} c_{\sigma(j) j} \le C$, and load $\sum_{j : \sigma(j) = i} p_{ij} \le T_i + p^{\max}_i \le 2 T_i$ for every machine $i$.
2. (Algorithm) If all $p_{ij}$, $c_{ij}$, $T_i$ and $x_{ij}$ are rational, such a $\sigma$ is computed from them in time polynomial in $|M|$, $|J|$ and the binary encoding length of these numbers.

Consequently, for the generalized assignment problem with rational data and a common load bound $T$, if an assignment of cost at most $C$ and makespan at most $T$ exists, one of cost at most $C$ and makespan at most $2T$ is found in polynomial time by solving the linear program (with $x_{ij} = 0$ imposed when $p_{ij} > T$) and rounding. The cost bound is what distinguishes this from the cost-free Lenstra–Shmoys–Tardos rounding theorem.

## Expansion

For each machine $i$ let $k_i = \lceil \sum_j x_{ij} \rceil$ (so $k_i = 0$ for a machine with no fractional job) and create $k_i$ slots $(i, 1), \dots, (i, k_i)$. Order the jobs with $x_{ij} > 0$ by nonincreasing $p_{ij}$ (ties by index) and pour their fractions $x_{ij}$ into the slots of machine $i$ in this order, each slot receiving total fraction exactly $1$ except possibly the last, so that a job may be split between two consecutive slots. This defines a fractional matching $x'$ between jobs and slots in which every job has total fraction $1$ and every slot at most $1$, with $\sum c\, x' = C$ when a slot inherits the cost $c_{ij}$ of its machine. The polytope of such fractional matchings is integral (the bipartite incidence matrix is totally unimodular), so a minimum-cost vertex is an integral matching that covers every job and costs at most $C$, using only job–slot pairs with $x'_{j,(i,s)} > 0$. Computationally, pad the job side with dummy jobs of cost $0$ to all slots to obtain a square matrix, give the pairs with $x' = 0$ a cost larger than the sum of all real costs, and run the Hungarian method in exact rational arithmetic; this takes time polynomial in the number of slots, at most $|J| + |M|$, and the encoding length.

Load bound: in machine $i$, the job matched to slot $(i, s)$ for $s \ge 2$ has processing time at most the smallest processing time poured into slot $(i, s - 1)$, which is a full slot, so this is at most that slot's average processing time $\sum_j p_{ij}\, x'_{j,(i,s-1)}$. Hence the load of machine $i$ is at most $p^{\max}_i$ (for slot $1$) plus the sum of these averages over the full slots, which is at most $\sum_j p_{ij} x_{ij} \le T_i$. Setting all costs to $0$ recovers the Lenstra–Shmoys–Tardos rounding theorem as a special case.

Key unstated prerequisites needed before this node is ready for formalization:

- The linear relaxation of the generalized assignment problem and its polynomial-time solvability on rational data.
- The slot construction (ordering jobs by processing time and pouring fractions into unit slots) and the resulting fractional job–slot matching of cost $C$.
- Integrality of the bipartite matching polytope with all jobs covered, and an exact polynomial-time minimum-cost bipartite matching algorithm on rational costs.
- The load bound comparing each slot's job with the previous full slot's average processing time, with the convention $\max \emptyset = 0$.

## Depends on

None.

## Proof depends on

- [Correctness of the Hungarian algorithm](../../../graph-algorithms/spanning-trees-flows-matchings/hungarian-algorithm.md)
- [An exact implementation of the Hungarian method on rational costs](../../../graph-algorithms/spanning-trees-flows-matchings/exact-hungarian-method-on-rational-costs.md)

## Sources

- D. B. Shmoys and É. Tardos, "An approximation algorithm for the generalized assignment problem", Mathematical Programming 62(1–3) (1993), 461–474, [https://doi.org/10.1007/bf01585178](https://doi.org/10.1007/bf01585178) (main theorem: rounding a fractional assignment of cost $C$ with machine loads $T_i$ to an integral assignment of cost at most $C$ with loads at most $T_i$ plus the largest fractionally assigned processing time, stated in the introduction; the slot construction and the minimum-cost bipartite matching argument in the body).
