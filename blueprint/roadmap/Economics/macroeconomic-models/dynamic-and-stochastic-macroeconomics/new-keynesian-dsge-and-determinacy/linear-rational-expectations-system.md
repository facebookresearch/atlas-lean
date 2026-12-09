# Linear rational expectations difference system

A linear discrete-time rational expectations system couples $n_1$ predetermined state variables with $n_2$ non-predetermined forward-looking jump variables driven by a uniformly bounded exogenous shock process.

Let $n_1, n_2 \ge 0$ with $n = n_1 + n_2 \ge 1$, let $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{n \times k}$ be real matrices, and let $\{z_t\}_{t=0}^{\infty}$ be an adapted exogenous $\mathbb{R}^k$-valued stochastic process satisfying the uniform expectation bound $\sup_{t \ge 0, \, j \ge 0} \mathbb{E}_t[\|z_{t+j}\|] \le M < \infty$ almost surely.

A **linear rational expectations system** partitions the endogenous vector into $X_t \in \mathbb{R}^{n_1}$ (predetermined, with $X_0$ given and $\mathbb{E}_t[X_{t+1}] = X_{t+1}$) and $P_t \in \mathbb{R}^{n_2}$ (non-predetermined, free to jump at $t = 0$) satisfying

$$
\begin{pmatrix} X_{t+1} \\ \mathbb{E}_t[P_{t+1}] \end{pmatrix} = A \begin{pmatrix} X_t \\ P_t \end{pmatrix} + B z_t, \qquad t \ge 0.
$$

A **non-explosive solution** is an adapted process $\{(X_t, P_t)\}_{t=0}^{\infty}$ solving the system for all $t \ge 0$ with initial state $X_0$ and satisfying the uniform bound $\sup_{t \ge 0} \mathbb{E}_0[\|X_t\| + \|P_t\|] < \infty$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Jean Blanchard and Charles M. Kahn, "The Solution of Linear Difference Models under Rational Expectations", *Econometrica* 48(5):1305–1311, 1980, [doi:10.2307/1912186](https://doi.org/10.2307/1912186), Section 1 (Equations (1)–(3), pp. 1305–1306).
