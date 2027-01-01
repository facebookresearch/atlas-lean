# Approximation rates of linear RNNs

Linear RNNs of width $m$ approximate a family of linear functionals at the rate $m^{-\alpha}$ when its step responses are smooth and their derivatives decay exponentially.

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, causal, regular and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$, with kernel $\rho = (\rho_1, \ldots, \rho_d)$ from the [kernel representation](kernel-representation-of-causal-time-homogeneous-functionals.md). For $i = 1, \ldots, d$, let $y_i(t) = \int_0^t \rho_i(s) \, ds$ for $t \ge 0$ and $y_i(t) = 0$ for $t < 0$. This $y_i$ is the response of the family to the unit step along the $i$-th standard basis vector of $\mathbb R^d$.

Suppose there are constants $\alpha \in \mathbb N_+$ and $\beta, \gamma > 0$ such that, for $i = 1, \ldots, d$, $y_i$ is $\alpha + 1$ times continuously differentiable on $\mathbb R$ and, for $k = 1, \ldots, \alpha + 1$,

$$
e^{\beta t} y_i^{(k)}(t) \to 0 \ \text{ as } t \to +\infty, \qquad \sup_{t \ge 0} \frac{|e^{\beta t} y_i^{(k)}(t)|}{\beta^k} \le \gamma .
$$

Then there is a constant $C(\alpha) > 0$, depending only on $\alpha$, such that for every $m \in \mathbb N_+$ there is a family $\{\hat H_t : t \in \mathbb R\}$ in the [width-$m$ linear RNN hypothesis space](linear-rnn-functionals.md) $\hat{\mathcal H}_m$ with

$$
\sup_{t \in \mathbb R} \|H_t - \hat H_t\| = \sup_{t \in \mathbb R} \ \sup_{\|x\|_{\mathcal X} \le 1} |H_t(x) - \hat H_t(x)| \le \frac{C(\alpha) \gamma d}{m^\alpha} .
$$

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)
- [Kernel representation of causal time-homogeneous linear functionals](kernel-representation-of-causal-time-homogeneous-functionals.md)
- [Linear continuous-time RNN functionals](linear-rnn-functionals.md)

## Proof depends on

- [Jackson's theorem for $k$ times continuously differentiable functions](../../../../Analysis/approximation-theory/jackson-theorem-for-differentiable-functions.md)

## Proof outline

Use the representative $\rho_i=y_i'$ and set $a=(\alpha+1)/\beta$ and $q_i(s)=\rho_i(-a\log s)/s$ for $0<s\le 1$. For $0\le j\le\alpha$, the derivative $q_i^{(j)}(s)$ is a linear combination, with coefficients depending only on $j$, of

$$
s^{-j-1}a^k y_i^{(k+1)}(-a\log s),\qquad 0\le k\le j.
$$

Each term is bounded by $(\alpha+1)^k\beta\gamma s^{\alpha-j}$ and tends to zero at zero by the weighted decay assumption. Thus $q_i$ extends by zero to a $C^\alpha$ function on $[0,1]$ with derivatives bounded by $O_\alpha(\beta\gamma)$. For $m\ge\alpha$, Jackson's theorem gives a polynomial $p_i$ of degree at most $m-1$ with uniform error $O_\alpha(\beta\gamma m^{-\alpha})$. With $s=e^{-t/a}$ the kernel $s p_i(s)$ uses the same $m$ exponential modes for every coordinate. Its $L^1$ error is $a\int_0^1|q_i(s)-p_i(s)|\,ds$, so the factor $\beta$ cancels. For $1\le m<\alpha$, use the zero network: $\int_0^\infty |y_i'(t)|\,dt\le\gamma$, and $m^\alpha\le\alpha^\alpha$. Summing the coordinate errors gives the stated bound.

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: the step responses (24), p. 12, and their kernel form (32), p. 13, and (62), p. 18; Theorem 10 with the decay conditions (25) and (26), p. 12, and its proof, pp. 18–20; §4.3 (the curse of memory), (33)–(39), pp. 13–14.
