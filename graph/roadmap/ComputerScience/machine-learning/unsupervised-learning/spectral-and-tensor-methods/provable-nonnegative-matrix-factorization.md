# Computing a nonnegative matrix factorization — provably

Arora, Ge, Kannan and Moitra showed that a nonnegative matrix factorization of inner dimension r can be computed exactly in polynomial time for every fixed r, and in time polynomial in all parameters under the separability condition.

**Theorem (Arora–Ge–Kannan–Moitra, 2016).** For a nonnegative matrix $M \in \mathbb{R}_{\ge 0}^{n \times m}$, its nonnegative rank is the least $r$ such that $M = AW$ with $A \in \mathbb{R}_{\ge 0}^{n \times r}$ and $W \in \mathbb{R}_{\ge 0}^{r \times m}$. Inputs have rational entries; let $b$ be the total bit length of the input. Running times count arithmetic operations, and the numbers involved have bit length polynomial in $b$ (for part 1, for each fixed $r$):

1. there is an algorithm that, given $M$ and $r$, decides whether the nonnegative rank of $M$ is at most $r$ using $(nm)^{O(2^rr^2)}$ arithmetic operations, the exponent being combinatorial and independent of $b$, in particular in polynomial time for every fixed $r$; when the answer is yes it outputs a factorization, whose entries may be algebraic rather than rational and are then described by defining polynomials and isolating intervals;
2. if there is an algorithm deciding whether the nonnegative rank is at most $r$ in time $(nm)^{o(r)}$, then 3-SAT on $N$ variables can be solved in time $2^{o(N)}$, contradicting the Exponential Time Hypothesis;
3. if $M$ admits a separable factorization $M = AW$ of inner dimension $r$, one in which for every $j \le r$ some row of $A$ is nonzero exactly in column $j$ (an anchor row), then a separable factorization $M = A'W'$ of some inner dimension $s \le r$ is computed exactly in time polynomial in $n$, $m$, $r$ and $b$, with rational entries; padding $A'$ with $r - s$ zero columns and $W'$ with $r - s$ arbitrary nonnegative rows gives a nonnegative factorization of inner dimension exactly $r$ when that is required. The inner dimension $s$ can be smaller than $r$ when $r$ is not minimal: for $A = I_3$ and $W$ with rows $(1, 0)$, $(0, 1)$, $(1/2, 1/2)$, every column of $A$ has an anchor row but the normalized rows of $M = AW$ have only two extreme points.

Only the exact separable case is claimed here; the source's noise-tolerant variant requires further conditions (a robust simplicial condition on $W$) and is not part of this statement.

## Expansion

For part 1, the existence of a factorization of inner dimension $r$ is expressed as a semialgebraic decision problem; the key step reduces the number of variables to $O(2^rr^2)$ by guessing, for the unknown factorization, the sign patterns of a few linear maps that determine $A$ and $W$ from $M$ through pseudo-inverses on chosen row and column sets, after which a quantifier-elimination algorithm runs in time $(nm)$ raised to the number of variables. Part 2 is a reduction from 3-SAT with low-dimensional gadgets. For part 3, discard zero rows and normalize each remaining row of $M$ to sum $1$; under separability every normalized row is a convex combination of the normalized anchor rows; consequently every vertex of the convex hull of the normalized rows is a normalized anchor row, but not conversely (in the $A = I_3$ example above, the normalized anchor row $(1/2, 1/2)$ is not a vertex). Since several rows of $M$ may be scalar multiples of the same anchor (duplicates), first keep one representative of each distinct normalized row; then a representative is a vertex exactly when it is not in the convex hull of the other representatives, which is decided by linear programming. Each vertex is a normalized anchor row (a convex combination of normalized anchor rows is extreme only if it is one of them), so there are $s \le r$ vertices, and they give $W'$ (up to row scaling), and $A'$ is obtained by solving the nonnegative linear systems expressing each normalized row in terms of them, which have rational solutions of bit length polynomial in $b$; each vertex row is its own anchor in $A'$, so the factorization is separable.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonnegative rank and its semialgebraic formulation.
- Quantifier elimination over the reals and variable reduction via pseudo-inverses.
- Separability and the identification of anchor rows as extreme points.

## Depends on

- [Karush–Kuhn–Tucker point of nonnegative matrix factorization](../non-negative-matrix-factorization/is-kktpoint.md)

## Proof depends on

- [Karush–Kuhn–Tucker point of nonnegative matrix factorization](../non-negative-matrix-factorization/is-kktpoint.md)

## Sources

- S. Arora, R. Ge, R. Kannan and A. Moitra, "Computing a nonnegative matrix factorization—provably", SIAM Journal on Computing 45(4) (2016), 1582–1611, [doi:10.1137/130913869](https://doi.org/10.1137/130913869) (Theorem 1.3 for the $(nm)^{O(2^rr^2)}$ algorithm; Theorem 1.5 for the ETH-type lower bound; Theorem 1.6 for exact separable factorization; Section 5, Theorem 5.7, for the noise-tolerant variant under a robust simplicial condition, not claimed here).
