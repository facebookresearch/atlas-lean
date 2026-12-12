# Inverse approximation theorem for linear RNNs: efficient approximation forces exponential decay

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, causal, regular and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$, with kernel $\rho = (\rho_1, \ldots, \rho_d)$ from the [kernel representation](kernel-representation-of-causal-time-homogeneous-functionals.md), and let $\alpha \in \mathbb N_+$. For $i = 1, \ldots, d$, let $y_i(t) = \int_0^t \rho_i(s) \, ds$ for $t \ge 0$ and $y_i(t) = 0$ for $t < 0$ (the source's step response $H_t(\mathbf e_i)$, evaluated through the kernel), and assume that $y_i$ is $\alpha + 1$ times continuously differentiable on $\mathbb R$.

Suppose that for each $m \in \mathbb N_+$ there is a [width-$m$ linear RNN](linear-rnn-functionals.md) with parameters $W_m \in \mathcal W_m$, $U_m = [u_{1,m}, \ldots, u_{d,m}] \in \mathbb R^{m \times d}$ and $c_m \in \mathbb R^m$, with step responses $\hat y_{i,m}(t) = \int_0^t c_m^\top e^{W_m s} u_{i,m} \, ds$ for $t \ge 0$, such that

$$
\lim_{m \to \infty} \ \sup_{t \ge 0} \big|\hat y_{i,m}^{(k)}(t) - y_i^{(k)}(t)\big| = 0, \qquad i = 1, \ldots, d, \ k = 1, \ldots, \alpha + 1 .
$$

Let $w_m = \max_j \operatorname{Re} \lambda_j$ over the eigenvalues $\lambda_j$ of $W_m$. Assume that the parameters are bounded in the Euclidean and spectral norms uniformly in $m$, and that there is $\beta > 0$ with $\limsup_{m \to \infty} w_m < -\beta$. Then

$$
e^{\beta t} y_i^{(k)}(t) \to 0 \ \text{ as } t \to +\infty, \qquad i = 1, \ldots, d, \ k = 1, \ldots, \alpha + 1 .
$$

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)
- [Kernel representation of causal time-homogeneous linear functionals](kernel-representation-of-causal-time-homogeneous-functionals.md)
- [Linear continuous-time RNN functionals](linear-rnn-functionals.md)

## Proof depends on

- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md)

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: Theorem 11, pp. 12–13, and its proof, pp. 20–21, with the RNN step responses (78), p. 20.
