# Utility maximization with random endowments

Let $S$ be an $\mathbb R^d$-valued semimartingale on a filtered probability space $(\Omega, \mathcal F, (\mathcal F_t)_{0 \le t \le T}, P)$ satisfying the usual conditions, and let $\mathcal M \ne \emptyset$ be the set of probability measures equivalent to $P$ under which $S$ is a local martingale.

- A *wealth process* is $X = x + H \cdot S$ for $x \in \mathbb R$ and a predictable $S$-integrable $H$; $\mathcal X(x)$ is the set of nonnegative wealth processes with $X_0 = x$. A process $X \in \mathcal X(x)$ is *maximal* if every $X' \in \mathcal X(x)$ with $X'_T \ge X_T$ has $X'_T = X_T$; a wealth process is *acceptable* if it is $X' - X''$ with $X'$ nonnegative and $X''$ maximal.
- $U : (0, \infty) \to \mathbb R$ is strictly concave, strictly increasing, continuously differentiable, with $U'(0) = \infty$ and $U'(\infty) = 0$, and $V(y) = \sup_{x > 0}(U(x) - xy)$ for $y \ge 0$. In expectations of $U$, $U(0)$ means $\inf_{x > 0} U(x)$ and $U$ is $-\infty$ at negative arguments; an expectation whose negative part has infinite integral is $-\infty$.
- For $\mathcal F_T$-measurable payoffs $f = (f_1, \dots, f_N)$ and $q \in \mathbb R^N$, $\langle q, f\rangle = \sum_i q_i f_i$ and $\mathcal X(x, q)$ is the set of acceptable $X$ with $X_0 = x$ and $X_T + \langle q, f\rangle \ge 0$. $\mathcal K$ is the interior of $\{(x, q) \in \mathbb R^{N+1} : \mathcal X(x, q) \ne \emptyset\}$, and the standing condition is $(x, 0) \in \mathcal K$ for all $x > 0$.
- The *primal value function* is

    $$u(x, q) = \sup_{X \in \mathcal X(x, q)} E[U(X_T + \langle q, f\rangle)], \qquad (x, q) \in \mathcal K.$$

- $\mathcal L$ is the relative interior of

    $$\{(y, r) \in \mathbb R^{N+1} : xy + \langle q, r\rangle \ge 0 \text{ for all } (x, q) \in \mathcal K\}$$

    and $\mathcal P = \{p \in \mathbb R^N : (1, p) \in \mathcal L\}$.

- $\mathcal Y(y)$ is the set of nonnegative processes $Y$ with $Y_0 = y$ such that $XY$ is a supermartingale for every $X \in \mathcal X(1)$; for $(y, r) \in \mathcal L$, $\mathcal Y(y, r)$ is the set of $Y \in \mathcal Y(y)$ with $E[Y_T(X_T + \langle q, f\rangle)] \le xy + \langle q, r\rangle$ for all $(x, q) \in \mathcal K$ and $X \in \mathcal X(x, q)$.
- The *dual value function* is $v(y, r) = \inf_{Y \in \mathcal Y(y, r)} E[V(Y_T)]$ for $(y, r) \in \mathcal L$, and $\tilde w(y) = \inf_{Y \in \mathcal Y(y)} E[V(Y_T)]$ for $y > 0$.

## Sources

- J. Hugonnier and D. Kramkov, "Optimal investment with random endowments in incomplete markets", *The Annals of Applied Probability* 14(2):845–864, 2004, <https://doi.org/10.1214/105051604000000134>, read from the IMS electronic reprint arXiv:math/0405293v1, which differs from the original only in pagination and typographic detail: Section 2, (1)–(12), the definitions of maximal and acceptable processes, and the definition of $\tilde w$ before Lemma 2.
