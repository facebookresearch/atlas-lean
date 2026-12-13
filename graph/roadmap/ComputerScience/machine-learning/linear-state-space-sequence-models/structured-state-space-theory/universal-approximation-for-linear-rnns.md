# Universal approximation for linear RNNs

Every continuous linear, causal, regular and time-homogeneous family of functionals is a uniform limit of linear RNN functionals.

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, causal, regular and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$. Then for every $\varepsilon > 0$ there is a family $\{\hat H_t : t \in \mathbb R\}$ in the [linear RNN hypothesis space](linear-rnn-functionals.md) $\hat{\mathcal H}$ such that

$$
\sup_{t \in \mathbb R} \|H_t - \hat H_t\| = \sup_{t \in \mathbb R} \ \sup_{\|x\|_{\mathcal X} \le 1} |H_t(x) - \hat H_t(x)| \le \varepsilon .
$$

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)
- [Linear continuous-time RNN functionals](linear-rnn-functionals.md)

## Proof depends on

- [Kernel representation of causal time-homogeneous linear functionals](kernel-representation-of-causal-time-homogeneous-functionals.md)
- [Polynomials in the decaying exponential are dense in L¹ of the half-line](../../../../Analysis/approximation-theory/polynomials-in-e-minus-t-are-dense-in-l1-of-the-half-line.md)

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: Theorem 7, p. 10, and its proof, pp. 17–18.
