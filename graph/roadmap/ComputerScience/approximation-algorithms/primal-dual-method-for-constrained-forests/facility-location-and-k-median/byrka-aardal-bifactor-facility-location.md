# Byrka–Aardal optimal bifactor facility location

Byrka and Aardal modify the Chudak–Shmoys LP rounding for metric facility location so that, in expectation, it pays at most about $1.6774$ times the LP facility cost and $1.3738$ times the LP connection cost, a point on the Jain–Mahdian–Saberi hardness curve. Mixing it with a greedy algorithm gives expected cost at most $1.5$ times the optimum.

**Theorem (Byrka and Aardal, 2010).** An instance of the *metric uncapacitated facility location problem* (UFL) consists of finite disjoint sets $F$ of facilities and $C$ of clients with $F \ne \emptyset$ and $C \ne \emptyset$, rational opening costs $f_i \ge 0$ for $i \in F$, and rational connection costs $c_{ij} \ge 0$ for $i \in F$, $j \in C$ satisfying $c_{ij} \le c_{ij'} + c_{i'j'} + c_{i'j}$ for all $i, i' \in F$ and $j, j' \in C$ (as is the case when $c$ is the restriction of a metric on $F \cup C$). A solution is a nonempty set $S \subseteq F$ of open facilities; its facility cost is $F_S = \sum_{i \in S} f_i$, its connection cost is $C_S = \sum_{j \in C} \min_{i \in S} c_{ij}$, and $\mathrm{OPT}$ is the minimum of $F_S + C_S$. The LP relaxation is: minimize $\sum_i f_i y_i + \sum_{i,j} c_{ij} x_{ij}$ subject to $\sum_i x_{ij} = 1$ for all $j$ and $0 \le x_{ij} \le y_i \le 1$; for a feasible $(x, y)$ write $F(y) = \sum_i f_i y_i$ and $C(x) = \sum_{i,j} c_{ij} x_{ij}$. Let $\gamma_0$ be the unique positive solution of

$$
\frac{1}{e} + \frac{1}{e^{\gamma_0}} - (\gamma_0 - 1)\left(1 - \frac{1}{e} + \frac{1}{e^{\gamma_0}}\right) = 0,
$$

so that $1.67735 < \gamma_0 < 1.67737$ (the source writes $\gamma_0 \approx 1.67736$), and put $\lambda_c^0 = 1 + 2e^{-\gamma_0}$, so that $1.37373 < \lambda_c^0 < 1.37375$; the decimal pair $(1.6774, 1.3738)$ used in the title of the source is an upper bound for $(\gamma_0, \lambda_c^0)$. All guarantees below are expectations over the algorithm's internal randomness, for every fixed instance.

(i) *Rounding guarantee.* There is a randomized polynomial-time algorithm $A_1(\gamma_0)$ that, given an optimal solution $(x^{\ast}, y^{\ast})$ of the LP relaxation with $F^{\ast} = F(y^{\ast})$ and $C^{\ast} = C(x^{\ast})$, outputs a solution $S$ with

$$
\mathbb{E}[F_S] \le \gamma_0 F^{\ast}, \qquad \mathbb{E}[C_S] \le \lambda_c^0\, C^{\ast}.
$$

If the LP is first solved with the scaled objective $\gamma_0 F(y) + \lambda_c^0 C(x)$ and the resulting optimum is rounded, then $\mathbb{E}[F_S + C_S] \le \gamma_0 F(y') + \lambda_c^0 C(x')$ for every feasible LP solution $(x', y')$; in particular $\mathbb{E}[F_S + C_S] \le \gamma_0 F_O + \lambda_c^0 C_O$ for every solution $O$, with $F_O$ and $C_O$ its facility and connection costs.

(ii) *Combination.* Running, with probability $p = 0.313$, the greedy algorithm of Jain, Mahdian and Saberi, whose output satisfies $F_S + C_S \le 1.11\,F^{\ast} + 1.7764\,C^{\ast}$, and otherwise $A_1(\gamma_0)$, gives a randomized polynomial-time algorithm with $\mathbb{E}[F_S + C_S] \le 1.5\,(F^{\ast} + C^{\ast}) \le 1.5\,\mathrm{OPT}$ (strictly less than $1.5\,(F^{\ast} + C^{\ast})$ whenever $F^{\ast} + C^{\ast} > 0$, with $0 \le 0$ when all costs vanish); returning the cheaper of the two outputs is at least as good.

*Deterministic benchmark (separate statement).* Call a deterministic algorithm a $(\lambda_f, \lambda_c)$-approximation if on every instance its output satisfies $F_S + C_S \le \lambda_f F_O + \lambda_c C_O$ for every solution $O$. Jain, Mahdian and Saberi showed that a deterministic polynomial-time $(\lambda_f, \lambda_c)$-approximation with $\lambda_c < 1 + 2e^{-\lambda_f}$ would imply $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log\log n)})$. The pair $(\gamma_0, \lambda_c^0)$ lies exactly on the curve $\lambda_c = 1 + 2e^{-\lambda_f}$; statement (i) is a guarantee in expectation for a randomized algorithm, not a per-output guarantee of this deterministic kind.

## Expansion

Algorithm $A_1(\gamma)$ scales the facility variables to $\bar{y} = \gamma y^{\ast}$ and splits facilities so that the solution is complete: each client $j$ has a set $\mathcal{C}_j$ of *close* facilities of total $\bar{y}$-mass $1$ and a set $\mathcal{D}_j$ of *distant* ones of total mass $\gamma - 1$. Write $D^C_{av}(j)$ and $D^C_{max}(j)$ for the average and maximum distance from $j$ to its close facilities and $D^D_{av}(j)$ for the average distance to its distant ones; with the client's fractional facility share $F^{\ast}_j \ge 0$, its fractional connection cost $C^{\ast}_j$ and the source's irregularity $r_\gamma(j) \in [0, 1]$ (Definition 3.2), one has $D^C_{av}(j) = C^{\ast}_j - (\gamma - 1)\, r_\gamma(j) F^{\ast}_j$ and $D^D_{av}(j) = C^{\ast}_j + r_\gamma(j) F^{\ast}_j$, and $C^{\ast} = \sum_j C^{\ast}_j$. The greedy clustering repeatedly picks, among the clients not yet clustered, one **minimizing $D^C_{av}(j) + D^C_{max}(j)$** as a cluster centre, and clusters with it every client sharing a close facility with it. Each centre opens exactly one of its close facilities, facility $i$ with probability $\bar{x}_{ij}$; every facility that is not close to a centre opens independently with probability $\bar{y}_i$; clients connect to the nearest open facility.

Each facility opens with probability $\bar{y}_i \le \gamma y^{\ast}_i$, so $\mathbb{E}[F_S] \le \gamma F^{\ast}$. Fix a non-centre client $j$ with centre $j'$. Clusters are disjoint, at most one facility of a cluster opens, and different clusters and unclustered facilities open independently; treating each cluster as one event, Lemma 4.3 gives probability $p_c \ge 1 - 1/e$ that a close facility of $j$ opens and probability $p_s \le e^{-\gamma}$ that no close or distant facility opens, and $p_d = 1 - p_c - p_s$ for the remaining case. Lemma 4.2 bounds the conditional expected distance to the nearest open facility of a set, given that one opens, by the $\bar{y}$-average distance to that set. In the last case $j$ uses the facility opened for $j'$; for $\gamma < 2$ Lemmas 3.3 and 4.2 bound its expected distance by $D^D_{av}(j) + D^C_{max}(j') + D^C_{av}(j')$, and the choice of centres gives $D^C_{max}(j') + D^C_{av}(j') \le D^C_{max}(j) + D^C_{av}(j)$, which is where the max-plus-average order is used (with $D^C_{max}(j) \le D^D_{av}(j)$). Summing over clients, the source obtains

$$
\mathbb{E}[C_S] \le (1 + 2p_s)\, C^{\ast} + \sum_{j \in C} F^{\ast}_j\, r_\gamma(j) \left(\frac{1}{e} + \frac{1}{e^{\gamma}} - (\gamma - 1)\left(1 - \frac{1}{e} + \frac{1}{e^{\gamma}}\right)\right).
$$

The coefficient of the irregularity term is exactly the left side of the defining equation of $\gamma_0$, so at $\gamma = \gamma_0$ it vanishes and $\mathbb{E}[C_S] \le (1 + 2e^{-\gamma_0}) C^{\ast}$, independently of the unknown values $r_\gamma(j) \ge 0$; at a rounded parameter such as $\gamma = 1.6774$ the coefficient is not zero, and the argument above does not apply verbatim. Statement (i) for an arbitrary comparator follows from the scaling step: the optimum of the scaled LP minimizes $\gamma_0 F + \lambda_c^0 C$ over the LP polytope, and the per-term bounds above are applied to it. Statement (ii) is linearity of expectation: $0.313 (1.11 F^{\ast} + 1.7764 C^{\ast}) + 0.687 (\gamma_0 F^{\ast} + \lambda_c^0 C^{\ast})$ has both coefficients below $1.5$ (about $1.4998$), and $F^{\ast} + C^{\ast} \le \mathrm{OPT}$.

A formalization needs the UFL LP, the complete-solution splitting, the max-plus-average greedy clustering, dependent rounding within clusters, the probability calculations for each client, the root $\gamma_0$ of the defining equation, and the combination with the greedy bifactor algorithm.

Key unstated prerequisites needed before this node is ready for formalization:

- Standard LP relaxation of UFL and the splitting of facilities that makes a fractional solution complete ($x_{ij} \in \{0, \bar{y}_i\}$).
- Greedy clustering by minimum $D^C_{av}(j) + D^C_{max}(j)$, with one facility opened per cluster, and the source's Lemma 3.3 for $\gamma < 2$.
- Probability bounds for clustered and independent openings with clusters treated as single events (the source's Lemma 4.3), and the conditional expected-distance bound (its Lemma 4.2).
- Existence, uniqueness and numerical bracketing of the positive root $\gamma_0$ of the defining equation.
- The $(1.11, 1.7764)$ guarantee of the Jain–Mahdian–Saberi greedy algorithm against the LP optimum, and linearity of expectation for randomized mixtures.

## Depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Proof depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Sources

- J. Byrka and K. Aardal, "An optimal bifactor approximation algorithm for the metric uncapacitated facility location problem", SIAM Journal on Computing 39(6) (2010), 2212–2231, [https://doi.org/10.1137/070708901](https://doi.org/10.1137/070708901) (bifactor definition and the Jain–Mahdian–Saberi limit curve in Section 1.1; Algorithm $A_1(\gamma)$ with clustering by minimum $D^C_{av} + D^C_{max}$ in Section 4; the root $\gamma_0 \approx 1.67736$ of Eq. (4.1) and Theorem 4.4 for the expected guarantee $\gamma_0 F^{\ast} + (1 + 2e^{-\gamma_0}) C^{\ast}$, with the scaling remark after its proof; Theorem 5.2 for the $1.5$ combination in expectation).
- K. Jain, M. Mahdian and A. Saberi, "A new greedy approach for facility location problems", Proceedings of the 34th Annual ACM Symposium on Theory of Computing (STOC 2002), 731–740, [https://doi.org/10.1145/509907.510012](https://doi.org/10.1145/509907.510012) (hardness of $(\lambda_f, \lambda_c)$-approximation in the weighted total-cost sense below the curve $\lambda_c = 1 + 2e^{-\lambda_f}$).
- M. Mahdian, Y. Ye and J. Zhang, "Approximation algorithms for metric facility location problems", SIAM Journal on Computing 36(2) (2006), 411–432, [https://doi.org/10.1137/s0097539703435716](https://doi.org/10.1137/s0097539703435716) (the $(1.11, 1.7764)$ bifactor guarantee used in the combination).
