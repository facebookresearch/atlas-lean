# Unbiasedness of the stop-state random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$

Let $n \ge 1$, and let $A = (a_{ij})$ be a real $n \times n$ matrix whose eigenvalues, real or complex, all have absolute value less than $1$. The page assumes that every entry of $A$ is nonnegative. Let $p_{ij} \ge 0$ and $v_{ij}$ ($1 \le i, j \le n$) be real numbers with $p_{ij} v_{ij} = a_{ij}$ for all $i, j$ and $\sum_{j=1}^{n} p_{ij} < 1$ for every $i$, and put $p_i = 1 - \sum_{j=1}^{n} p_{ij}$, so that $p_i > 0$. Fix a state $i$ and run the random walk on $\{1, \dots, n\}$ that starts at $i$ and, at each state $k$ it reaches, stops with probability $p_k$ and otherwise moves to the state $l$ with probability $p_{kl}$, independently of its earlier steps. Its path has the [law of completed paths](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md) from $i$ for the stop probabilities $p_k$ and the kernel $(p_{kl})$: for every $m \ge 0$ and all states $i_1, \dots, i_m$, the walk follows the route $i = i_0 \to i_1 \to \dots \to i_m$ and then stops with probability

$$p_{i_0 i_1} p_{i_1 i_2} \cdots p_{i_{m-1} i_m} \, p_{i_m}.$$

For a state $j$, let $G_{ij} = v_{i_0 i_1} v_{i_1 i_2} \cdots v_{i_{m-1} i_m} / p_j$ when the walk stops at $i_m = j$ after the route $i_0 \to i_1 \to \dots \to i_m$ (for $m = 0$ the product is $1$, so $G_{ii} = 1/p_i$ when the walk stops at once), and $G_{ij} = 0$ when it stops at a state other than $j$. Then $I - A$ is invertible, where $I$ is the $n \times n$ identity matrix, $G_{ij}$ is integrable, and

$$\mathbb{E}[G_{ij}] = \bigl((I - A)^{-1}\bigr)_{ij}.$$

## Remarks

The page adds the assumption that every entry of $A$ is nonnegative.

Forsythe and Leibler, p. 127: "Let $B$ be a matrix of order $n$ whose inverse is desired, and let $A = I - B$, where $I$ is the unit matrix. For any matrix $M$, let $\lambda_r(M)$ denote the $r$-th proper value of $M$, and let $M_{ij}$ denote the element of $M$ in the $i$-th row and $j$-th column. The present method presupposes that (1) $\max_r |1 - \lambda_r(B)| = \max_r |\lambda_r(A)| < 1$." Also p. 127: "For $1 \le i, j \le n$ pick probabilities $p_{ij} \ge 0$ and corresponding "value factors" $v_{ij}$, subject only to the conditions that $p_{ij} v_{ij} = a_{ij}$ and $\sum_{j=1}^{n} p_{ij} < 1$."

## Depends on

- [Law of completed paths from a start state](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md)

## Proof depends on

- [Entries of the matrix power $A^{k+1}$ as sums over walks](../../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/pow-succ-apply-eq-sum-prod-cons-snoc.md)
- [Neumann series under a spectral radius below one](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Sources

- G. E. Forsythe and R. A. Leibler, "Matrix inversion by a Monte Carlo method", *Mathematical Tables and Other Aids to Computation* 4 (31) (1950), 127–129, read in the scan of the issue in the Internet Archive, <https://archive.org/details/sim_mathematics-of-computation_1950-07_4_31>: the condition (1), the expansion (2) $(B^{-1})_{ij} = ([I - A]^{-1})_{ij} = \sum_{k=0}^{\infty} (A^k)_{ij}$, the urn game and the payment $G_{ij}$ (pp. 127–128), and Theorem 1 with its proof (p. 128).
