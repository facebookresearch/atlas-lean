# Two-layer neural network with one-step gradient feature learning

In the one-step gradient feature-learning model of Ba et al. in the proportional regime $n/d \to \psi_1$ and $N/d \to \psi_2$, a two-layer network initialized with $(W_0)_{ij} \sim \mathcal{N}(0, 1/d)$ and $a_{0, j} \sim \mathcal{N}(0, 1/N)$ takes one first-layer gradient step $W_1 = W_0 + \eta \sqrt{N} G_0$ before fitting the second layer by ridge regression on an independent split.

Let $n, N, d \ge 1$ be integers in the proportional regime of Ba et al. Assumption 1 with $n / d \to \psi_1 \in (0, \infty)$ and $N / d \to \psi_2 \in (0, \infty)$. Consider a two-layer neural network $f(x; W, a) = \frac{1}{\sqrt{N}} a^\top \sigma(W^\top x)$ with weight matrix $W \in \mathbb{R}^{d \times N}$, independent Gaussian initializations $(W_0)_{ij} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1/d)$ and $a_{0, j} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1/N)$, and smooth activation $\sigma : \mathbb{R} \to \mathbb{R}$ satisfying Ba et al. Assumption 1.

Given a first training split $(X, y) \in \mathbb{R}^{n \times d} \times \mathbb{R}^n$ from a single-index teacher $y_i = f^*(x_i) + \varepsilon_i$ ($x_i \sim \mathcal{N}(0, I_d)$), define the negative first-layer empirical gradient (Ba et al. Equation (2.1))

$$
G_0 = -\nabla_W \left[\frac{1}{2 n} \sum_{i=1}^n \bigl(f(x_i; W_0, a_0) - y_i\bigr)^2\right] = \frac{1}{n} X^\top \left(\left(\frac{1}{\sqrt{N}} (y - f(X; W_0, a_0)) a_0^\top\right) \odot \sigma'(X W_0)\right),
$$

and update $W_1 = W_0 + \eta \sqrt{N} \, G_0$ with learning-rate parameter $\eta > 0$ (so $G_0 = \frac{1}{\eta \sqrt{N}}(W_1 - W_0)$). Then fit the second-layer weights $\hat{a}_\lambda \in \mathbb{R}^N$ by ridge regression with penalty $\lambda > 0$ using the updated conjugate-kernel features $\phi_{\mathrm{CK}}(x) = \frac{1}{\sqrt{N}} \sigma(W_1^\top x)$ on an independent split $(\tilde{X}, \tilde{y})$ of size $n$ (Equation (4.1)).

## Depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)
- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Sources

- J. Ba, M. A. Erdogdu, T. Suzuki, Z. Wang, D. Wu, and G. Yang, *High-dimensional asymptotics of feature learning: how one gradient step improves the representation*, Advances in Neural Information Processing Systems 35 (NeurIPS 2022), 37932–37946, Section 2, Assumption 1, and Equations (2.1) and (4.1). <https://doi.org/10.52202/068431-2749>
