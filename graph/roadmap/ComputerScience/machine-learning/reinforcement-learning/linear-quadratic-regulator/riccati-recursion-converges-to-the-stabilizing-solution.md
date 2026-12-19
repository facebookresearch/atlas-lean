# The Riccati recursion converges to the stabilizing solution

Let $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$, $C \in \mathbb{R}^{q \times n}$, put $Q = C^\top C$, and let $R \in \mathbb{R}^{m \times m}$ be symmetric positive definite. For $M \in \mathbb{R}^{n \times n}$, let

$$\mathcal{R}(M) = Q + A^\top M A - A^\top M B (R + B^\top M B)^{-1} B^\top M A$$

be the [Riccati update](riccati-map.md) and $K(M) = (R + B^\top M B)^{-1} B^\top M A$ the [Riccati gain](riccati-gain.md), where the inverse of a singular matrix is taken to be $0$, and let $M_{j+1} = \mathcal{R}(M_j)$ be the [Riccati recursion](riccati-cost-to-go.md) from $M_0$. A square real matrix is **convergent** if all its eigenvalues, complex ones included, have modulus less than $1$. Say that $(A,B)$ is **stabilizable** if some $F \in \mathbb{R}^{m \times n}$ makes $A+BF$ convergent, and that $(C,A)$ is **detectable** if some $L \in \mathbb{R}^{n \times q}$ makes $A+LC$ convergent.

1. **Zero terminal cost, without detectability.** If $(A,B)$ is stabilizable, the recursion from $M_0=0$ is nondecreasing ($M_{j+1} - M_j$ is positive semidefinite for every $j$) and bounded above in the positive semidefinite order (some $X$ has $X - M_j$ positive semidefinite for every $j$), and it converges to a positive semidefinite matrix $P$ with $P=\mathcal{R}(P)$.
2. **Arbitrary terminal cost and stability.** If $(A,B)$ is stabilizable and $(C,A)$ is detectable, then for every positive semidefinite $P$ with $P = \mathcal{R}(P)$ (part 1 gives one):
    - the recursion from every positive semidefinite $M_0$ converges to $P$;
    - the closed-loop matrix $A-BK(P)$ is convergent;
    - $P$ is the only positive semidefinite solution of the algebraic Riccati equation $P = \mathcal{R}(P)$;
    - for every positive semidefinite $M_0$ there are $a\ge0$ and $0<\theta<1$ with $\|M_j-P\|\le a\theta^j$ for all $j\ge0$, in the Euclidean operator norm.
3. **Uniqueness among stabilizing solutions, without detectability.** If $P_1, P_2$ are positive semidefinite with $P_i = \mathcal{R}(P_i)$ and both $A-BK(P_i)$ are convergent, then $P_1=P_2$.

## Sources

- B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Prentice-Hall, 1979, <https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF>, Section 4.4, pp. 76–83: equations (4.1)–(4.6); the suboptimal-filter bound and monotonicity from zero (pp. 78–80, using complete detectability of the filter's observation pair); the steady-state stability argument using complete stabilizability of its process pair; convergence from nonzero initial covariances (pp. 81–82); and uniqueness of the nonnegative definite solution under both hypotheses (p. 82). These are stated there for the variance equation (4.1) of the Kalman filter, which is the recursion above under $F = A^\top$, $H = B$, $G = C^\top$ and process-noise covariance $I$. The footnote on p. 77 excludes singular innovation covariance; positive definite $R$ ensures nonsingularity here. The source proves convergence from every $M_0$ from the start $M_0 = \rho I$ and a sandwich (pp. 81–82) and gives the geometric rate for $M_0 = \rho I$ (p. 81); the rate for every $M_0$ and part 3 are derived here.
