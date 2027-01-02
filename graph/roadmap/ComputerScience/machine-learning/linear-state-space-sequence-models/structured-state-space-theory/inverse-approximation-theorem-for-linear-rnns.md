# Inverse approximation theorem for linear RNNs: efficient approximation forces exponential decay

This is the inverse approximation theorem matching the [approximation rates of linear RNNs](approximation-rates-of-linear-rnns.md): if the step responses of a family are approximated, with their derivatives, by linear RNNs with uniformly bounded parameters and uniformly exponentially decaying state semigroups, then those derivatives decay exponentially.

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, causal, regular and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$, with kernel $\rho = (\rho_1, \ldots, \rho_d)$ from the [kernel representation](kernel-representation-of-causal-time-homogeneous-functionals.md), and let $\alpha \in \mathbb N_+$. For $i = 1, \ldots, d$, let $y_i(t) = \int_0^t \rho_i(s) \, ds$ for $t \ge 0$ and $y_i(t) = 0$ for $t < 0$, the response of the family to the unit step along the $i$-th standard basis vector of $\mathbb R^d$, and assume that $y_i$ is $\alpha + 1$ times continuously differentiable on $\mathbb R$.

Suppose that for each $m \in \mathbb N_+$ there is a [width-$m$ linear RNN](linear-rnn-functionals.md) with parameters $W_m \in \mathcal W_m$, $U_m = [u_{1,m}, \ldots, u_{d,m}] \in \mathbb R^{m \times d}$ and $c_m \in \mathbb R^m$, with step responses $\hat y_{i,m}(t) = \int_0^t c_m^\top e^{W_m s} u_{i,m} \, ds$ for $t \ge 0$, such that

$$
\lim_{m \to \infty} \ \sup_{t \ge 0} \big|\hat y_{i,m}^{(k)}(t) - y_i^{(k)}(t)\big| = 0, \qquad i = 1, \ldots, d, \ k = 1, \ldots, \alpha + 1 .
$$

Assume that $\sup_m \big(\|c_m\|_2 + \|U_m\|_2 + \|W_m\|_2\big) < \infty$, where $\|\cdot\|_2$ is the Euclidean norm on vectors and the spectral norm on matrices. Require constants $C,\beta,\delta>0$, independent of $m$, such that $\|e^{tW_m}\|_2\le C e^{-(\beta+\delta)t}$ for all $m$ and $t\ge0$. This uniform bound, stronger than a spectral gap alone, bounds each $c_m^\top W_m^{k-1}e^{tW_m}u_{i,m}$ by a constant times $e^{-(\beta+\delta)t}$ in absolute value. Passing to the limit in $m$ gives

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

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: Theorem 11 (the parameters bounded in 2-norm uniformly in $m$), pp. 12–13, and its proof, pp. 20–21, with the RNN step responses (78), p. 20.
