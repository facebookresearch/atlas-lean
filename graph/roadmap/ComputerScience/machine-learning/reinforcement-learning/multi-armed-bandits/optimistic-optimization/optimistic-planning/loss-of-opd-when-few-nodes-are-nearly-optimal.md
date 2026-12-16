# Loss of OPD when few nodes are nearly optimal

Let $0 < \gamma < 1$ and let the action set $A$ have $K \ge 2$ elements. In the
[planning tree](planning-tree-of-a-deterministic-system.md) from a state of a deterministic system, for
$\varepsilon \ge 0$ and an integer $d \ge 0$ let

$$
p_d(\varepsilon) = K^{-d} \, \bigl|\{a \in A^d : v(a) \ge v^* - \varepsilon\}\bigr|
$$

be the fraction of the nodes of depth $d$ whose value is within $\varepsilon$ of $v^*$. Suppose that there are
$\beta \in [0, \log K / \log(1/\gamma)]$, an integer $d_0 \ge 0$ and $c > 0$ such that for every integer $d \ge d_0$

$$
p_d\Bigl(\frac{\gamma^d}{1 - \gamma}\Bigr) \le c \Bigl(\frac{\gamma^d}{1 - \gamma}\Bigr)^\beta,
$$

and let $\kappa = K \gamma^\beta$, which lies in $[1, K]$. Then there are $C > 0$ and an integer $N$, not depending on
$n$, such that for every $n \ge N$ and every choice of the rules of [OPD](opd.md), the
[loss](loss-of-a-recommended-action.md) of OPD after $n$ rounds satisfies

- $r_n \le C \, n^{-\log(1/\gamma)/\log \kappa}$ if $\kappa > 1$;
- $r_n \le C \, \gamma^{(1-\gamma)^\beta n / c}$ if $\kappa = 1$.

The powers with exponents $\beta$, $-\log(1/\gamma)/\log\kappa$ and $(1-\gamma)^\beta n / c$ are real powers.

Hren and Munos require $p_d(\varepsilon) \le c\,\varepsilon^\beta$ for every $d \ge d_0$ and every
$\varepsilon \ge 0$. For $\beta > 0$ this holds for no system: as $A$ is finite, the value of each node is the largest
value of its children, so some node of each depth $d$ has value $v^*$, and $p_d(\varepsilon) \ge K^{-d}$ for every
$\varepsilon \ge 0$, while $c\,\varepsilon^\beta$ tends to $0$ with $\varepsilon$. Their proof uses the inequality at
depth $d$ only at $\varepsilon = \gamma^d / (1 - \gamma)$, which is the hypothesis stated here.

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Loss of a recommended action](loss-of-a-recommended-action.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)
- [Cardinality of a finite set](../../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Loss of OPD in terms of the depth of its tree](loss-of-opd.md)
- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 4.2, the
  definition of $p_d$ (p. 9) and Theorem 3 with its proof (pp. 10–11).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.5, Theorem 5.1 (p. 97), a version under a
  hypothesis on the branching factor of the nearly optimal nodes.
