# Primal–dual algorithm for weighted set cover

Let $E = \{e_1, \dots, e_n\}$ be a nonempty finite ground set, $S_1, \dots, S_m \subseteq E$ subsets with $S_1 \cup \dots \cup S_m = E$ (distinct indices may name the same set), and $w_1, \dots, w_m \ge 0$ weights. Let $f = \max_i |\{j : e_i \in S_j\}|$ be the [frequency](frequency.md), the largest number of sets containing one element, let $\mathrm{OPT}$ be the [optimum](optimum.md), the infimum of the weights $\sum_{j \in I} w_j$ of the index sets $I$ whose sets cover $E$, and let $Z^*_{LP}$ be the [relaxation value](relaxation-value.md), the infimum of $\sum_j w_j x_j$ over $x \ge 0$ with $\sum_{j : e_i \in S_j} x_j \ge 1$ for every $i$.

The [primal–dual algorithm](run.md) starts from $y = 0$ and $I = \emptyset$. At each [step](step.md) it picks an element $e_i$ not covered by $\{S_j : j \in I\}$ and a set $S_\ell \ni e_i$ of least [slack](slack.md) $w_\ell - \sum_{k : e_k \in S_\ell} y_k$ among the sets containing $e_i$, adds that slack to $y_i$, and adds $\ell$ to $I$. Whichever element and set are picked at each step:

1. some run of the algorithm reaches an $I$ whose sets cover $E$;
2. every run of $k$ steps has $k \le n$, its $y$ is [dual feasible](dual-feasible.md) ($y \ge 0$ and $\sum_{i : e_i \in S_j} y_i \le w_j$ for every $j$), every chosen set has slack $0$, and if its sets do not yet cover $E$ the run can take another step;
3. when the chosen sets cover $E$,

$$\sum_{j \in I} w_j \le f \sum_{i=1}^n y_i \le f \cdot Z^*_{LP} \le f \cdot \mathrm{OPT}.$$

## Background

- [Chvátal's bound](../greedy-set-cover/weighted-greedy-set-cover-approx.md): the weighted greedy algorithm, a different algorithm with a harmonic-number guarantee.
- [Weighted vertex cover by the pricing method](../weighted-vertex-cover-by-the-pricing-method/README.md): the case $f = 2$.
- [Goemans–Williamson integrality gap for proper constrained forest problems](../primal-dual-method-for-constrained-forests/exists-forest-cost-le-of-lp-feasible.md): a primal–dual analysis of the same shape.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, §1.4 (weak duality), §1.5 (Algorithm 1.1, Theorem 1.9) and §7.1 (Algorithm 7.1, Theorem 7.1 and its proof).
- R. Bar-Yehuda and S. Even, "A linear-time approximation algorithm for the weighted vertex cover problem", *Journal of Algorithms* 2 (1981), 198–203, the origin of the algorithm as attributed in the notes to Chapter 1 of Williamson and Shmoys.
