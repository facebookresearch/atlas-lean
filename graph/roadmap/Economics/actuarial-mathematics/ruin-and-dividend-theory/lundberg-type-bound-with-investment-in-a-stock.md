# Lundberg-type bound for the ruin probability with investment in a stock

On a probability space $(\Omega,\mathcal A,P)$, let $R(t, x) = x + ct - \sum_{0 \le i < N(t)} X_i$, where $t \ge 0$, $x \ge 0$, $c \in \mathbb R$, $N$ is a Poisson process with intensity $\lambda > 0$ and almost surely right-continuous paths, and $X_0, X_1, \dots$ are measurable independent copies of a positive random variable $X=X_0$, independent of $N$. The claim indices start at zero, and the sum is empty when $N(t)=0$. Let $h(r) = E[e^{rX}] - 1$ and suppose there is $r_\infty \in (0, \infty]$ such that $e^{rX}$ is integrable for every real $r < r_\infty$ and $h(r) \to \infty$ as $r \uparrow r_\infty$. The limit is along real arguments approaching the endpoint from below, and means $r \to +\infty$ when $r_\infty=+\infty$.

Let $W$ be a standard Brownian motion independent of $R(\cdot,0)$, let $a, b \in \mathbb R$ with $a \ne 0$ and $b \ne 0$, put $W_{a,b}(t) = at + bW(t)$, and let $\mathbb F=(\mathcal F_t)_{t\ge0}$ be the natural filtration
\[
\mathcal F_t=\sigma\bigl(R(s,0),W(s):0\le s\le t\bigr).
\]
Assume that $(R(t,0),W(t))$ is strongly measurable for every $t\ge0$.

Let $\mathcal K$ be the class of all strongly predictable real-valued processes $K$ for $\mathbb F$ such that $\int_0^t K(s)^2\,ds<\infty$ almost surely for every $t\ge0$. For $K\in\mathcal K$, let
\[
Y(t, x, K) = R(t, x) + \int_0^t K(s)\, dW_{a,b}(s), \qquad
\Psi(x, K) = P[Y(t, x, K) < 0 \text{ for some } t \ge 0].
\]
Here the stock integral means
\[
\int_0^t K(s)\,dW_{a,b}(s)
=a\int_0^t K(s)\,ds+bJ_K(t),
\]
where $J_K$ is a chosen process with continuous paths for every $\omega\in\Omega$ such that, for every fixed $t\ge0$, the Itô integrals
\[
\int_0^t \max(-n,\min(K(s),n))\,dW(s)
\]
converge to $J_K(t)$ in probability as $n\to\infty$. If no such continuous process exists, set $J_K\equiv0$. Probabilities take values in the extended nonnegative reals. Let $\Psi^*(x)$ be the infimum of $\Psi(x,K)$ over all $K\in\mathcal K$.

Then the equation
\[
\lambda h(r) = cr + \frac{a^2}{2b^2}
\]
has a unique solution $\hat r \in (0, r_\infty)$, and $\Psi^*(x) \le e^{-\hat r x}$ for every $x \ge 0$. If moreover $X$ is integrable, $E[X] < c/\lambda$, and $\nu > 0$ is any positive solution of $\lambda h(r) = cr$ for which $e^{\nu X}$ is integrable, then $\hat r > \nu$.

## Expansion

Statement prerequisites:

None. The statement defines the model in full.

Proof prerequisites:

No proof is written here yet.

## Sources

- J. Gaier, P. Grandits and W. Schachermayer, "Asymptotic ruin probabilities and optimal investment", *Annals of Applied Probability* 13(3):1054–1076, 2003, <https://doi.org/10.1214/aoap/1060202834>, Section 2, (2)–(9); Section 3, (10), Theorem 1 and Lemma 2 (existence and uniqueness of $\hat r$ for $a, b \ne 0$).
