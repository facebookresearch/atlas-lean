# Moser–Scheder full derandomization of Schöning's algorithm

Moser and Scheder derandomize Schöning's random-walk algorithm completely: $k$-SAT on $n$ variables is solvable deterministically in time $(2(k-1)/k)^{n + o(n)}$, matching Schöning's randomized bound up to the $o(n)$ term in the exponent.

**Theorem (Moser and Scheder, 2011).** Fix an integer $k \ge 3$. There is a deterministic algorithm that, given a $k$-CNF formula $F$ (a finite set of clauses, each a disjunction of at most $k$ literals) over $n$ Boolean variables, decides whether $F$ is satisfiable and, if it is, outputs a satisfying assignment, in time

$$
\Big( \frac{2(k-1)}{k} \Big)^{n + o(n)} ,
$$

where the $o(n)$ term depends on $k$ only, and polynomial factors in the input size are absorbed (for fixed $k$, $F$ has at most $(2n + 1)^k$ clauses).

## Expansion

Schöning's algorithm combines a random initial assignment with a random walk of $3n$ steps that repeatedly picks an unsatisfied clause and flips a random literal of it. The deterministic version replaces the random start by a covering code: a set of centers such that every assignment is within Hamming distance $r$ of some center, of size $2^n/\binom{n}{r}$ up to a $2^{o(n)}$ factor, constructed deterministically by covering blocks of slowly growing length and taking direct sums. It replaces the random walk by a deterministic search for a satisfying assignment within a Hamming ball of radius $r$ around a center, the problem Ball-$k$-SAT. Dantsin et al. solved Ball-$k$-SAT deterministically in time $k^r$; the new ingredient is a deterministic algorithm for the promise version of this problem running in time $(k-1)^{r + o(r)}$, obtained by derandomizing the walk's choices of literals with covering codes over the alphabet $\{1, \dots, k\}$ instead of trying all $k$ literals of each unsatisfied clause.

Optimizing the radius $r = n/k$ balances the number of centers $2^n / \binom{n}{n/k}$ against $(k-1)^{n/k}$, giving $(2(k-1)/k)^{n + o(n)}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Schöning's random-walk algorithm and its success probability $(k/(2(k-1)))^n$ up to polynomial factors.
- Deterministic construction of covering codes for $\{0,1\}^n$ of size $2^n/\binom{n}{r}$ up to $2^{o(n)}$ factors.
- Ball-$k$-SAT: finding a satisfying assignment within Hamming distance $r$ of a given one when one exists, solved deterministically in $(k-1)^{r + o(r)}$ time in the promise version.
- Covering codes in $[k]^t$ used to derandomize the choice of literal in each walk step.

## Depends on

None.

## Proof depends on

- [Schöning's algorithm on the randomized word RAM](schoening-amplified-algorithm.md)
- [Success probability of one Schöning trial](schoening-trial-success-probability.md)

## Sources

- R. A. Moser and D. Scheder, "A full derandomization of Schöning's k-SAT algorithm", Proceedings of the Forty-Third Annual ACM Symposium on Theory of Computing (STOC 2011), 245–252, [https://doi.org/10.1145/1993636.1993670](https://doi.org/10.1145/1993636.1993670) (main result, as stated in the abstract: a deterministic algorithm for $k$-SAT running in time $(2(k-1)/k)^{n + o(n)}$).
