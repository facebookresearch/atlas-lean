# Divisor methods as optimization

For a divisor method of apportionment given by a signpost sequence $s$, a seat vector that sums to the house size is an apportionment of the weights $v$ exactly when it satisfies the max–min inequality $\max_j s(x_j)/v_j \le \min_j s(x_j + 1)/v_j$, and exactly when it minimizes the product $\prod_j \prod_{n \le x_j,\ s(n) > 0} s(n)/v_j$ over all such seat vectors; in particular divisor apportionments always exist.

## Idea

A divisor method scales all weights by a common multiplier and rounds with fixed signposts; the question is whether a multiplier giving exactly the house size exists. Gaffke and Pukelsheim show that the divisor apportionments are exactly the minimizers of a product of signposts over the finite set of feasible seat vectors, so existence follows because a finite set of numbers has a minimum. Moving one seat from one party to another multiplies the goal function by a ratio of signposts, which turns optimality into the max–min inequality.

## Statements

- [Divisor apportionments are the optimal seat vectors](divisor-apportionment-optimality.md)
- [Multiple divisor apportionments occur exactly at ties](multiple-divisor-apportionments.md): when the apportionment is not unique
- [Signpost sequences, rounding rules and the divisor apportionment set](signpost-rounding-and-apportionment-set.md): the definitions

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>.
