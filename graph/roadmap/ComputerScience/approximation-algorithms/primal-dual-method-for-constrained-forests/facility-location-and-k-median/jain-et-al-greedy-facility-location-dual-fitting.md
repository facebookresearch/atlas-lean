# Jain–Mahdian–Markakis–Saberi–Vazirani greedy facility location by dual fitting

Jain, Mahdian, Markakis, Saberi and Vazirani analyze greedy algorithms for metric facility location by dual fitting: the greedy run defines a dual solution which, scaled by a factor bounded by a factor-revealing LP, is feasible. This gives approximation ratios $1.861$ and $1.61$.

**Theorem (Jain, Mahdian, Markakis, Saberi and Vazirani, 2003).** An instance of the *metric uncapacitated facility location problem* (UFL) consists of finite disjoint sets $F$ of facilities and $C$ of clients with $F \ne \emptyset$ and $C \ne \emptyset$, rational opening costs $f_i \ge 0$ for $i \in F$, and rational connection costs $c_{ij} \ge 0$ for $i \in F$, $j \in C$ satisfying $c_{ij} \le c_{ij'} + c_{i'j'} + c_{i'j}$ for all $i, i' \in F$ and $j, j' \in C$ (as is the case when $c$ is the restriction of a metric on $F \cup C$). A solution is a nonempty set $S \subseteq F$ of open facilities; its facility cost is $F_S = \sum_{i \in S} f_i$, its connection cost is $C_S = \sum_{j \in C} \min_{i \in S} c_{ij}$, and $\mathrm{OPT}$ is the minimum of $F_S + C_S$. Write $n = |F| + |C|$ and $m = |F|\,|C| \ge 1$. Running times count arithmetic operations and comparisons on the input numbers, with the instance given as the list of opening costs and the full matrix of connection costs. There are deterministic algorithms with the following guarantees.

(i) An algorithm running in time $O(m \log m)$ (for $m \ge 2$; constant time when $m = 1$) outputs a solution $S$ with $F_S + C_S \le 1.861\,\mathrm{OPT}_{\mathrm{LP}} \le 1.861\,\mathrm{OPT}$.

(ii) An algorithm running in time $O(n^3)$ outputs a solution $S$ with $F_S + C_S \le 1.61\,\mathrm{OPT}_{\mathrm{LP}} \le 1.61\,\mathrm{OPT}$.

Here $\mathrm{OPT}_{\mathrm{LP}} \le \mathrm{OPT}$ is the optimum of the standard LP relaxation (minimize $\sum_i f_i y_i + \sum_{i,j} c_{ij} x_{ij}$ subject to $\sum_i x_{ij} = 1$ for every $j \in C$ and $0 \le x_{ij} \le y_i$).

## Expansion

Both algorithms are greedy: clients raise budgets $\alpha_j$ uniformly and pay towards facilities, a facility opens when the payments cover its cost (in the second algorithm, already connected clients may also offer to switch, paying with the savings $c_{i'j} - c_{ij}$), and clients reaching an open facility are connected. The budgets $\alpha_j$ pay exactly for the solution, so $F_S + C_S = \sum_j \alpha_j$, but $\alpha$ need not be dual feasible. *Dual fitting* shows that $\alpha/\gamma$ is feasible for the dual of the LP relaxation, so $F_S + C_S \le \gamma\,\mathrm{OPT}_{\mathrm{LP}}$. The worst ratio $\gamma$ is bounded by the optimum of a *factor-revealing LP*: for a single facility and the $k$ clients it could serve, the constraints that the greedy order and the triangle inequality impose on their budgets and distances form an LP in the budgets, whose supremum over $k$ is the approximation ratio; the authors bound these suprema by $1.861$ and $1.61$ respectively.

A formalization needs the UFL LP and its dual, the payment identity for the greedy algorithms, the reduction of dual feasibility to the factor-revealing LP, and the bounds on its optimum value for all $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- Standard LP relaxation of UFL, its dual, and weak duality.
- Payment identity: in each greedy algorithm the total of the client budgets equals the cost of the computed solution.
- Factor-revealing LP lemma: if for every $k$ the LP describing one facility star with $k$ clients has value at most $\gamma$, then the budgets scaled by $1/\gamma$ are dual feasible.
- Upper bounds on the factor-revealing LP values: $1.861$ for the first algorithm and $1.61$ for the second, uniformly in $k$.

## Depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Proof depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Sources

- K. Jain, M. Mahdian, E. Markakis, A. Saberi and V. V. Vazirani, "Greedy facility location algorithms analyzed using dual fitting with factor-revealing LP", Journal of the ACM 50(6) (2003), 795–824, [https://doi.org/10.1145/950620.950621](https://doi.org/10.1145/950620.950621) (main theorems for the two greedy algorithms, with factors $1.861$ and $1.61$ against the LP relaxation and running times $O(m \log m)$ and $O(n^3)$, stated in Section 1 and proved via the factor-revealing LPs in the body).
