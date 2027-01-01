# Derandomizing Johnson's assignment by conditional expectations

In the setting of [Johnson's random assignment](johnson-random-assignment-half-approximation.md), set the variables $x_1, \dots, x_n$ one after another: having set $x_1, \dots, x_i$ to $b_1, \dots, b_i$, set $x_{i+1}$ to true if $E[W \mid x_1 \leftarrow b_1, \dots, x_i \leftarrow b_i, x_{i+1} \leftarrow \mathrm{true}] \ge E[W \mid x_1 \leftarrow b_1, \dots, x_i \leftarrow b_i, x_{i+1} \leftarrow \mathrm{false}]$ and to false otherwise, where $W$ is the weight of the satisfied clauses and the variables not yet set are true independently with probability $1/2$. The resulting assignment satisfies clauses of total weight at least $E[W]$ for the uniformly random assignment, hence at least half of the total weight and half of the maximum. The conditional expectation is a sum, over the clauses, of the weight times the conditional probability that the clause is satisfied; this probability is $1$ if the variables already set satisfy the clause and $1 - 2^{-k}$ otherwise, where $k$ is the number of literals of the clause on variables not yet set. For rational weights encoded in binary, each conditional expectation can be computed in time polynomial in the input bit length.

## Depends on

- [Johnson's random assignment satisfies half of the weight in expectation](johnson-random-assignment-half-approximation.md)
- [Weight satisfied by a truth assignment](satisfied-weight.md)
- [Expected weight of a randomized assignment](expected-weight.md)

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, [electronic edition](https://www.designofapproxalgs.com/book.pdf): Section 5.2, "Derandomization" (pp. 108–109): the sequential choice that maximizes the conditional expectation, the inequality $E[W \mid x_1 \leftarrow b_1, \dots, x_{i+1} \leftarrow b_{i+1}] \ge E[W \mid x_1 \leftarrow b_1, \dots, x_i \leftarrow b_i]$, and the computation of the conditional probability of a clause.
