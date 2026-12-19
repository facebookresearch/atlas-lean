# Linear continuous-time RNN functionals

Fix $d \ge 1$ and let $\mathcal X = C_0(\mathbb R, \mathbb R^d)$ be the [input space of continuous signals vanishing at infinity](causal-time-homogeneous-linear-functionals-on-signals.md). For a width $m \ge 1$, let $\mathcal W_m$ be the set of real $m \times m$ matrices all of whose eigenvalues have negative real parts. A **linear continuous-time recurrent neural network** of width $m$ with parameters $W \in \mathcal W_m$, $U \in \mathbb R^{m \times d}$ and $c \in \mathbb R^m$ has hidden state $h_t \in \mathbb R^m$ and output $\hat y_t \in \mathbb R$ with

$$
\hat y_t = c^\top h_t, \qquad \frac{d h_t}{d t} = W h_t + U x_t,
$$

and initial condition $h_{-\infty} = 0$. Its output is

$$
\hat H_t(x) = \int_0^\infty c^\top e^{W s} U x_{t-s} \, ds, \qquad t \in \mathbb R, \ x \in \mathcal X.
$$

The **linear RNN hypothesis space** of width $m$ is the set $\hat{\mathcal H}_m$ of all families $\{\hat H_t : t \in \mathbb R\}$ obtained in this way, and $\hat{\mathcal H} = \bigcup_{m \ge 1} \hat{\mathcal H}_m$.

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)

## Proof depends on

None.

## Related topics

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md): the general continuous-time linear state-space model

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: §4, the linear RNN dynamics (17), its solution (18), the stable matrices (19) and the hypothesis space (20), p. 9.
