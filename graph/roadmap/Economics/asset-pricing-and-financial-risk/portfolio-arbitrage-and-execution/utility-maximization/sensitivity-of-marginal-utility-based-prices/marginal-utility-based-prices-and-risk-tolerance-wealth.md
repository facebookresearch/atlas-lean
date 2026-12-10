# Marginal utility-based prices and risk-tolerance wealth processes

Let $S$ be an $\mathbb R^d$-valued semimartingale on $(\Omega, \mathcal F, (\mathcal F_t)_{0 \le t \le T}, P)$ with $\mathcal F = \mathcal F_T$, the discounted prices of $d$ stocks, wealth processes $X = x + \int H\,dS$, and $\mathcal X(x)$ the nonnegative ones with $X_0 = x$. Let $\mathcal Q \ne \emptyset$ be the set of $Q \sim P$ under which every $X \in \mathcal X(1)$ is a local martingale. Maximal and acceptable processes, $\mathcal X(x, q)$ and the cone $\mathcal K$ are as in [utility maximization with random endowments](../optimal-investment-with-random-endowments/utility-maximization-with-random-endowments.md), for $m$ claims $f = (f_i)$ with $\|f\| \le X_T$ for some $X \in \mathcal X(x_0)$.

- $U : (0, \infty) \to \mathbb R$ is strictly concave, strictly increasing, continuously differentiable, with $U'(0) = \infty$, $U'(\infty) = 0$ and $\limsup_{x \to \infty} xU'(x)/U(x) < 1$. The value functions are

    $$u(x, q) = \sup_{X \in \mathcal X(x, q)} E[U(X_T + \langle q, f\rangle)]$$

    and $u(x) = u(x, 0)$, assumed finite for some $x > 0$; $X(x)$ denotes the optimizer for $u(x)$ and $Y(y)$ the optimizer for $v(y) = \inf_{Y \in \mathcal Y(y)} E[V(Y_T)]$, where $\mathcal Y(y)$ is the set of nonnegative supermartingales $Y$ with $Y_0 = y$ and $XY$ a supermartingale for all $X \in \mathcal X(1)$.

- *Assumption on $U$*: $U$ is twice continuously differentiable and its relative risk aversion $A(x) = -xU''(x)/U'(x)$ satisfies $c_1 < A(x) < c_2$ for constants $0 < c_1 < c_2 < \infty$.
- A vector $p \in \mathbb R^m$ is a *marginal utility-based price* at $(x, q) \in \mathcal K$ if $u(x, q) \ge u(x', q')$ for every $(x', q') \in \mathcal K$ with $x + \langle q, p\rangle = x' + \langle q', p\rangle$; their set is $\mathcal P(x, q)$, and $p(x)$ denotes the unique element of $\mathcal P(x, 0)$ when it exists. The *sensitivity parameters* at $x$ are a vector $p'(x)$ and a matrix $D(x)$ with

    $$\lim_{|\Delta x| + \|q\| \to 0}\ \sup_{p \in \mathcal P(x + \Delta x, q)} \frac{\|p - (p(x) + p'(x)\Delta x + D(x)q)\|}{|\Delta x| + \|q\|} = 0.$$

- For $x > 0$ such that $X(x)$ exists, the *risk-tolerance wealth process* $R(x)$ is the maximal wealth process with $R_T(x) = -U'(X_T(x))/U''(X_T(x))$, when it exists.
- *Assumption on the market at $x$*: the semimartingale $(1/X(x), S/X(x))$ is sigma-bounded. *Assumption on the claims at $x$*: with $y = u'(x)$, $dR(x)/dP = X_T(x)Y_T(y)/(xy)$ and $\mathcal M^2(x)$ the square-integrable $R(x)$-martingales $M = \int H\,d(1/X(x), S/X(x))$ with $M_0 = 0$, there are $c > 0$ and $M \in \mathcal M^2(x)$ with $\sum_i x|f_i|/X_T(x) \le c + M_T$. A family $f$ is *nonredundant* if $\langle q, f\rangle$ is not the terminal value of a maximal wealth process for any $q \ne 0$.
- For nonnegative random variables, $g \succeq_2 h$ means $\int_0^t P(g \ge s)\,ds \ge \int_0^t P(h \ge s)\,ds$ for all $t \ge 0$.

## Sources

- D. Kramkov and M. Sîrbu, "Sensitivity analysis of utility-based prices and risk-tolerance wealth processes", *The Annals of Applied Probability* 16(4):2140–2194, 2006, <https://doi.org/10.1214/105051606000000529>, read from the IMS electronic reprint arXiv:math/0702413v1, which differs from the original only in pagination and typographic detail: Section 2, (9)–(22), (27)–(28), Definition 1 and Assumptions 1–4; Section 5, Definition 2 and the definition of $\succeq_2$ before Theorem 6.
