# Unbiasedness of the visit-sum random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$

Let $n \ge 1$, and let $A = (a_{ij})$ be a real $n \times n$ matrix whose eigenvalues, real or complex, all have absolute value less than $1$. Let $p_{ij} \ge 0$ and $v_{ij}$ ($1 \le i, j \le n$) be real numbers with $p_{ij} v_{ij} = a_{ij}$ for all $i, j$ and $\sum_{j=1}^{n} p_{ij} \le 1$ for every $i$, and put $p_i = 1 - \sum_{j=1}^{n} p_{ij}$. The page assumes that every entry of $A$ is nonnegative and that $p_i > 0$ for every $i$. Fix a state $i$ and run the random walk on $\{1, \dots, n\}$ that starts at $i$ and, at each state $k$ it reaches, stops with probability $p_k$ and otherwise moves to the state $l$ with probability $p_{kl}$, independently of its earlier steps. Its path has the [law of completed paths](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md) from $i$ for the stop probabilities $p_k$ and the kernel $(p_{kl})$: for every $m \ge 0$ and all states $i_1, \dots, i_m$, the walk follows the route $i = i_0 \to i_1 \to \dots \to i_m$ and then stops with probability

$$p_{i_0 i_1} p_{i_1 i_2} \cdots p_{i_{m-1} i_m} \, p_{i_m}.$$

Let $x_0 = i, x_1, \dots, x_N$ be the states the walk visits, in order, where $N$ is its number of moves, and give it the mass $V_0 = 1$ at the start and $V_{t+1} = V_t \, v_{x_t x_{t+1}}$ after its move from $x_t$ to $x_{t+1}$. For a state $j$, let

$$M_{ij} = \sum_{t=0}^{N} V_t \, [x_t = j]$$

be the total mass carried through $j$ on the visits of the walk to $j$, where $[x_t = j]$ is $1$ if $x_t = j$ and $0$ otherwise; the start counts as a visit when $j = i$, and a move from $j$ to $j$ counts as a new visit. Then $I - A$ is invertible, where $I$ is the $n \times n$ identity matrix, $M_{ij}$ is integrable, and

$$\mathbb{E}[M_{ij}] = \bigl((I - A)^{-1}\bigr)_{ij}.$$

## Remarks

The page adds the assumption that every entry of $A$ is nonnegative, and the assumption that every stop probability $p_i$ is positive.

The source's claims beyond the statement above. Having defined the walk, its mass and the visit sum $M_{ij}$ (pp. 78–79), Wasow states that $E[G_{ij}] = E[M_{ij}]$ whenever $p_j \neq 0$, for the payment $G_{ij}$ of the stop-state estimator, and proves it directly by summing over the paths from $i$ to $j$ (p. 79).

## Depends on

- [Law of completed paths from a start state](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md)

## Proof depends on

- [Unbiasedness of the stop-state random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$](stop-state-estimator-of-inverse-matrix-entries.md)
- [Survival weight of a fixed-length path](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/survival-weight.md)

## Sources

- W. R. Wasow, "A note on the inversion of matrices by random walks", *Mathematical Tables and Other Aids to Computation* 6 (38) (1952), 78–81, read in the scan of the issue in the Internet Archive, <https://archive.org/details/sim_mathematics-of-computation_1952-04_6_38>: the random walk with stop probabilities $p_\nu$ (p. 78), the mass $V$, the payment $G_{ij}$, the matrix $a_{ij} = p_{ij} v_{ij}$ with $B = I - A$ and $\beta_{ij}$ the elements of $B^{-1}$, the theorem of Forsythe and Leibler, the visit sum $M_{ij}$, and the identity $E[G_{ij}] = E[M_{ij}]$ for $p_j \neq 0$ with its proof by summing over the paths from $P_i$ to $P_j$ (p. 79).
- G. E. Forsythe and R. A. Leibler, "Matrix inversion by a Monte Carlo method", *Mathematical Tables and Other Aids to Computation* 4 (31) (1950), 127–129, Theorem 1 (p. 128).
