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

Hren and Munos ask for $p_d(\varepsilon) \le c\,\varepsilon^\beta$ at every depth $d \ge d_0$ and every
$\varepsilon \ge 0$; the hypothesis here asks for it only at $\varepsilon = \gamma^d / (1 - \gamma)$. They state the two
rates with $O(\cdot)$, where this page gives the constants $C$ and $N$.

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Loss of a recommended action](loss-of-a-recommended-action.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)
- [Cardinality of a finite set](../../../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Real power of a real number](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Real logarithm](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Loss of OPD in terms of the depth of its tree](loss-of-opd.md)
- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)
- [Optimistic planning for deterministic systems (OPD)](opd.md)
- [Closed form of a finite geometric sum](../../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Number of functions between finite sets](../../../../../../../Combinatorics/elementary-enumeration/number-of-functions-between-finite-sets.md)
- [Tail of a geometric series](../../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Real power of a real number](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Logarithm to a base](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithms-to-an-arbitrary-base/change-of-base-with-a-total-real-logarithm.md)
- [A logarithm to a base above one lies below a number exactly when the argument lies below the power](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/logb-lt-iff-lt-rpow.md)
- [Logarithm of a reciprocal](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log-inv.md)
- [Real power with a natural exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md)
- [Real powers of a base at most one decrease with the exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-exponent-ge.md)
- [Real power with a sum exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-add.md)
- [Real power of a quotient](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/div-rpow.md)
- [Real power with a product exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md)
- [Real powers with a nonpositive exponent reverse the order](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-nonpos.md)
- [Real power of a product](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/mul-rpow.md)
- [Real power with a negated exponent](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-neg.md)
- [Real power with exponent one](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-one.md)
- [Real power with exponent zero](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-zero.md)

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 4.2, the
  definition of $p_d$ (p. 9) and Theorem 3 with its proof (p. 10).
