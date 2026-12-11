# Linear rational expectations difference system

A linear discrete-time rational expectations system couples $n_1$ predetermined state variables with $n_2$ non-predetermined forward-looking jump variables driven by a uniformly bounded exogenous shock process.

Let $n_1, n_2 \ge 0$ and $k \ge 0$ be natural numbers with $n = n_1 + n_2 \ge 1$, let $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{n \times k}$ be real matrices, and let $\{z_t\}_{t=0}^{\infty}$ be an adapted exogenous $\mathbb{R}^k$-valued stochastic process on a filtered probability space $(\Omega,\mathcal F,\mu,(\mathcal F_t)_{t\ge0})$. The shock vectors and their norms are integrable at every time and satisfy the uniform expectation bound $\sup_{t \ge 0, \, j \ge 0} \mathbb{E}_t[\|z_{t+j}\|] \le M < \infty$ almost surely, for one deterministic nonnegative real $M$, simultaneously for all natural $t,j$. Either endogenous block and the shock block may be empty. Vector spaces carry their Borel σ-algebras, all vector norms are Euclidean, and $\mathbb E_t$ denotes conditional expectation given $\mathcal F_t$.

A **linear rational expectations system** partitions the endogenous vector into $X_t \in \mathbb{R}^{n_1}$ (predetermined, with $X_0=x_0$ almost surely for a given integrable, $\mathcal F_0$-measurable random vector $x_0$, including deterministic initial states, and $\mathbb{E}_t[X_{t+1}] = X_{t+1}$ almost surely for every $t$) and $P_t \in \mathbb{R}^{n_2}$ (non-predetermined, free to jump at $t = 0$) satisfying

$$
\begin{pmatrix} X_{t+1} \\ \mathbb{E}_t[P_{t+1}] \end{pmatrix} = A \begin{pmatrix} X_t \\ P_t \end{pmatrix} + B z_t, \qquad t \ge 0.
$$

The processes $X$ and $P$ are adapted; $X_t$, $P_t$, and $\|X_t\|+\|P_t\|$ are integrable at every time. The stochastic equations hold almost surely simultaneously for all natural times. Concatenation places the state coordinates before the jump coordinates, and no initial value for $P_0$ is prescribed.

A **non-explosive solution** is an adapted process $\{(X_t, P_t)\}_{t=0}^{\infty}$ solving the system for all $t \ge 0$ with initial state $X_0$ and satisfying the uniform bound $\sup_{t \ge 0} \mathbb{E}_0[\|X_t\| + \|P_t\|] < \infty$ almost surely. More precisely, almost surely there is a finite nonnegative bound, possibly depending on the sample point but independent of time, for all these time-zero conditional expectations.

The system is represented by its solution predicate together with its non-explosive solution predicate, each defined exactly by these conditions. Neither predicate is required to hold for any process.

## Sources

- Olivier Jean Blanchard and Charles M. Kahn, “The Solution of Linear Difference Models under Rational Expectations”, *Econometrica* 48 (1980), 1305–1311, [doi:10.2307/1912186](https://doi.org/10.2307/1912186), for the state–jump model. The two conditional first-moment bounds above are the conventions adopted here.
- Robert Kollmann and Stefan Zeugner, “Blanchard and Kahn’s (1980) Solution for a Linear Rational Expectations Model with One State Variable and One Jump Variable: The Correct Formula”, *The Manchester School* 86 (2018), 49–51, Appendix, equation (A1), [doi:10.1111/manc.12180](https://doi.org/10.1111/manc.12180), for the general block equation.
