# Gradient flow for empirical logistic loss

Continuous-time gradient flow for the empirical logistic loss solves $\dot{w}(t) = -\nabla \mathcal{L}(w(t))$ from $w(0) = w_0$, with unique global solution on $[0, \infty)$ because $\nabla \mathcal{L}$ is globally Lipschitz.

Let $d \ge 1$, $n \ge 1$, and $S = \{(x_i, y_i)\}_{i=1}^n \subset \mathbb{R}^d \times \{-1, +1\}$. For the empirical logistic loss $\mathcal{L}(w) = \sum_{i=1}^n \ell(y_i \langle w, x_i \rangle)$ with $\ell(z) = \log(1 + e^{-z})$, its gradient is

$$
\nabla \mathcal{L}(w) = -\sum_{i=1}^{n} \frac{y_i x_i}{1 + e^{y_i \langle w, x_i \rangle}}, \qquad w \in \mathbb{R}^d.
$$

Because $0 < \ell''(z) = \frac{e^z}{(1 + e^z)^2} \le \frac{1}{4}$ for every $z \in \mathbb{R}$, the Hessian satisfies $0 \preceq \nabla^2 \mathcal{L}(w) \preceq \frac{1}{4} X^\top X$ (where $X^\top X = \sum_{i=1}^n x_i x_i^\top$), so $\nabla \mathcal{L}$ is globally $L$-Lipschitz with $L = \frac{1}{4} \|X^\top X\|_{\mathrm{op}}$.

Given an initial vector $w_0 \in \mathbb{R}^d$, the **logistic gradient flow** is the unique continuously differentiable trajectory $w : [0, \infty) \to \mathbb{R}^d$ solving the initial-value problem

$$
\dot{w}(t) = -\nabla \mathcal{L}(w(t)) \quad (t \ge 0), \qquad w(0) = w_0.
$$

(Scaling $\mathcal{L}$ by $1/n$ rescales time $t \mapsto t / n$ without changing the trajectory curve or directional limits.)

## Depends on

- [Derivative of the softplus function](../../../supervised-learning/logistic-regression-and-support-vector-machines/has-deriv-at-log-one-add-exp.md)
- [Negative log-likelihood of logistic regression](../../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Proof depends on

- [Derivative of the softplus function](../../../supervised-learning/logistic-regression-and-support-vector-machines/has-deriv-at-log-one-add-exp.md)
- [Negative log-likelihood of logistic regression](../../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society (2012), Chapter 2 (global Picard–Lindelöf existence and uniqueness for globally Lipschitz vector fields). <https://doi.org/10.1090/gsm/140>
- K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*, Eighth International Conference on Learning Representations (ICLR 2020), Section 3 (gradient flow setup for logistic and exponential losses). <https://openreview.net/forum?id=SJeLIgBKPS>
