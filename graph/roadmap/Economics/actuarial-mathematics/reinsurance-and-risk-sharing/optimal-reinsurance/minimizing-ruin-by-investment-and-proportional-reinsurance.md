# Minimizing the ruin probability by investment and proportional reinsurance

Let $X^{01}_t = u + ct - \sum_{i=1}^{N_t} Y_i$ be a classical risk process: $c > 0$, $N$ a Poisson process of rate $\lambda > 0$, and $Y_1, Y_2, \dots$ independent of $N$, independent and identically distributed with a continuous distribution function $G$, $G(0) = 0$. Let $S_t = u + ct - X^{01}_t$ and let $Z_t = \exp\bigl(\sigma W_t + (\mu - \tfrac12 \sigma^2) t\bigr)$ with $\sigma, \mu > 0$ and $W$ a standard Brownian motion independent of $X^{01}$. Let the reinsurance premium rate $c : [0, 1] \to [0, \infty]$ be decreasing and continuous with $c(1) = 0$ and $\lim_{b \uparrow 1} c(b)/(1 - b) > 0$, such that for some $\underline b > 0$, $c(b) > c$ for $b < \underline b$ and $c(b) \le c$ for $b \ge \underline b$, and with $c(0) < \infty$ if $E[Y_1] = \infty$.

A strategy is a pair $(A, b)$ of processes predictable with respect to the smallest right-continuous filtration making $(X^{01}, W)$ adapted, with $A$ locally bounded and $b_t \in [0, 1]$. The controlled surplus solves

$$dX_t = \bigl(c - c(b_t) + \mu A_t\bigr)\, dt + \sigma A_t\, dW_t - b_t\, dS_t, \qquad X_0 = u,$$

with ruin time $\tau = \inf\{t \ge 0 : X_t < 0\}$, and $\delta(u) = \sup_{(A, b)} P[\tau = \infty]$. Let $f : [0, \infty) \to [0, \infty)$ be strictly increasing, twice continuously differentiable, and, with $f(x) = 0$ for $x < 0$, a solution of

$$\sup_{b \in [0, 1]} \sup_{A \ge 0} \Bigl[\tfrac12 \sigma^2 A^2 f''(u) + \bigl(c - c(b) + \mu A\bigr) f'(u) + \lambda\bigl(E[f(u - bY_1)] - f(u)\bigr)\Bigr] = 0, \qquad u \ge 0.$$

Then $f$ is bounded and $\delta(u) = f(u)/f(\infty)$. The strategy $(A^*(X_{t-}), b^*(X_{t-}))$ is optimal, where $A^*(x) = -\mu f'(x)/(\sigma^2 f''(x))$ and $b^*(x)$ maximizes the left-hand side at $u = x$. In particular there is at most one such solution with $f(0) = 1$.

## Depends on

None. The statement defines the model in full.

## Proof depends on

No proof is written here yet.

## Sources

- H. Schmidli, "On minimizing the ruin probability by investment and reinsurance", *Annals of Applied Probability* 12(3):890–907, 2002, <https://doi.org/10.1214/aoap/1031863173>, Section 1 (the model and the assumptions on $c(b)$), Section 2, equations (1) and (2), and Theorem 1.
