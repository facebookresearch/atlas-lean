# No optimal strategy despite no-arbitrage

Let $U : \mathbb R \to \mathbb R$ be the concave, strictly increasing function with $U(0) = 0$ and derivative $U'(x) = 1 + 1/n^2$ on $]n - 1, n]$ for $n \ge 1$ and $U'(x) = 3 - 1/n^2$ on $]n, n + 1]$ for $n \le -1$. Let $T = 1$, $\mathcal F_0$ trivial, $S_0 = 0$, $P(S_1 = 1) = 3/4$ and $P(S_1 = -1) = 1/4$. In the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md) with initial capital $0$, no-arbitrage holds and the dynamic-programming values are finite, but $\sup_{\varphi \in \mathbb R} E\, U(\varphi S_1) = \pi^2/6$ is not attained.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof

$U'$ takes the values $\dots, 3 - \frac19, 3 - \frac14, 2$ on $\dots, ]-3, -2], ]-2, -1], ]-1, 0]$ and $2, 1 + \frac14, 1 + \frac19, \dots$ on $]0, 1], ]1, 2], ]2, 3], \dots$; it is nonincreasing and positive, so $U$ is concave and strictly increasing, with $1 < U' \le 2$ on $]0, \infty[$ and $2 \le U' < 3$ on $]-\infty, 0]$. (NA) holds because $S_1$ takes both signs. The function

$$g(\varphi) = E\, U(\varphi S_1) = \frac34 U(\varphi) + \frac14 U(-\varphi)$$

has one-sided derivatives $\frac14 (3 U'(\varphi) - U'(-\varphi))$, which are positive: for $\varphi > 0$, $3 U'(\varphi) > 3 > U'(-\varphi)$; for $\varphi \le 0$, $3 U'(\varphi) \ge 6 > 2 \ge U'(-\varphi)$. So $g$ is strictly increasing. For integers $n \ge 0$, $U(n) = n + \sum_{j \le n} j^{-2}$ and $U(-n) = -3n + \sum_{j \le n} j^{-2}$, so $g(n) = \sum_{j=1}^n j^{-2} \uparrow \pi^2/6$. Hence $\sup_\varphi g(\varphi) = \pi^2/6$, and since $g$ is strictly increasing the supremum is not attained. For the finiteness of the dynamic-programming values, $U_0(x) = \sup_\varphi \frac34 U(x + \varphi) + \frac14 U(x - \varphi)$ is finite for every $x$: the same derivative bounds show $\varphi \mapsto \frac34 U(x + \varphi) + \frac14 U(x - \varphi)$ is increasing, and $U(x + \varphi) - (x + \varphi)$ and $U(x - \varphi) - 3(x - \varphi)$ stay bounded as $\varphi \to \infty$ (the excess slopes $1/n^2$ are summable), so the limit is $\frac32 x + K$ for a constant $K$.

The function $U$ grows linearly at $+\infty$, so it does not satisfy the asymptotic elasticity bound at $+\infty$ of the existence theorem.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 7, Example 7.3.
