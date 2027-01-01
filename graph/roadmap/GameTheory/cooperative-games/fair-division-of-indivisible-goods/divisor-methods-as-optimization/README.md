# Divisor methods as optimization

For a divisor method of apportionment given by a signpost sequence $s$, nonnegative weights $v \ne 0$ with support $\mathrm{supp}(v) = \{j : v_j > 0\}$, and a house size $h$ satisfying the house size assumption ($h \ge \#\mathrm{supp}(v)$ when $s(1) = 0$), a feasible seat vector, one that sums to $h$, gives no seat to a zero weight and, when $s(1) = 0$, gives at least one seat to each positive weight, is an apportionment of $v$ exactly when it satisfies the max–min inequality $\max_{j \in \mathrm{supp}(v)} s(x_j)/v_j \le \min_{j \in \mathrm{supp}(v)} s(x_j + 1)/v_j$, and exactly when it minimizes the product $\prod_{j \in \mathrm{supp}(v)} \prod_{n \le x_j,\ s(n) > 0} s(n)/v_j$ over all feasible seat vectors; in particular, under the house size assumption divisor apportionments exist.

## Idea

A divisor method scales all weights by a common multiplier and rounds with fixed signposts; the question is whether a multiplier giving exactly the house size exists. Gaffke and Pukelsheim show that the divisor apportionments are exactly the minimizers of a product of signposts over the finite set of feasible seat vectors, which the house size assumption makes nonempty, so existence follows because a finite nonempty set of numbers has a minimum. Moving one seat from one party to another multiplies the goal function by a ratio of signposts, which turns optimality into the max–min inequality.

## Statements

- [Divisor apportionments are the optimal seat vectors](divisor-apportionment-optimality.md)
- [Divisor apportionment set](divisor-apportionment-set.md)
- [Feasible seat vector](feasible-seat-vector.md)
- [Goal function of the divisor apportionment problem](goal-function.md)
- [Max–min inequality](max-min-inequality.md)
- [Multiple divisor apportionments occur exactly at ties](multiple-divisor-apportionments.md): when the apportionment is not unique
- [Rounding rule of a signpost sequence](rounding-rule.md)
- [Signpost sequence](signpost-sequence.md)
- [The rounding rule takes one value or two consecutive values](rounding-rule-values.md)

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>; published version, deposited on F. Pukelsheim's University of Augsburg page: <https://www.math.uni-augsburg.de/htdocs/emeriti/pukelsheim/2008b.pdf>.
