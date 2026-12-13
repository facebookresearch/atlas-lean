# One-step feature training of a two-layer ReLU network

Damian, Lee and Soltanolkotabi's Algorithm 1 trains a symmetrically initialized two-layer ReLU network on a sample by removing the sample's linear fit, taking one weight-decayed gradient step on the first layer, redrawing the biases, and running weight-decayed gradient descent on the second layer alone.

Let $d \ge 1$ and $n \ge 1$ be integers, let $m \ge 2$ be an even integer, and let $(x_1, y_1), \dots, (x_n, y_n) \in \mathbb{R}^d \times \mathbb{R}$ be a sample. Let $\sigma(t) = \max(0, t)$ be the ReLU activation, with $\sigma'(t) = \mathbf{1}[t \ge 0]$.

**Network.** The network is the [two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md) of width $m$, with outer weights $a = (a_1, \dots, a_m) \in \mathbb{R}^m$, inner weights $w_1, \dots, w_m \in \mathbb{R}^d$, the rows of a matrix $W \in \mathbb{R}^{m \times d}$, and biases $b = (b_1, \dots, b_m) \in \mathbb{R}^m$; write $f_\theta(x) = \sum_{j=1}^m a_j \, \sigma(w_j \cdot x + b_j)$ for $\theta = (a, W, b)$.

**Symmetric initialization.** The $m$ neurons form $m/2$ disjoint pairs. For one neuron of each pair, draw $a_j \sim \mathrm{Unif}\{-1, 1\}$ and $w_j \sim \mathcal{N}(0, \tfrac{1}{d} I_d)$, all these draws independent of each other, across the pairs as well, and of the sample, and set $b_j = 0$; the other neuron of the pair gets the outer weight $-a_j$ and the same inner weight $w_j$ and bias $b_j$. The initial parameters $\theta^{(0)} = (a^{(0)}, W^{(0)}, b^{(0)})$ then satisfy $f_{\theta^{(0)}} = 0$ (Section 2.2).

**Loss.** The empirical squared loss on the (preprocessed) sample is $\mathcal{L}(\theta) = \frac{1}{n} \sum_{i=1}^n (f_\theta(x_i) - y_i)^2$.

**Algorithm 1.** Given learning rates $\eta_t > 0$, weight decays $\lambda_t \ge 0$ and a number of steps $T \ge 2$:

1. **Preprocess the data.** Set $\alpha = \frac{1}{n} \sum_{i=1}^n y_i$ and $\beta = \frac{1}{n} \sum_{i=1}^n y_i x_i \in \mathbb{R}^d$, and replace each label $y_i$ by $y_i - \alpha - \beta \cdot x_i$. The loss $\mathcal{L}$ below uses these replaced labels.
2. **One first-layer step.** Set $W^{(1)} = W^{(0)} - \eta_1 \bigl[\nabla_W \mathcal{L}(\theta^{(0)}) + \lambda_1 W^{(0)}\bigr]$.
3. **Redraw the biases.** Re-initialize $b_j \sim \mathcal{N}(0, 1)$, $j = 1, \dots, m$, independently of each other over all $m$ neurons (also within a pair) and independently of the sample and of $\theta^{(0)}$, and keep $b$ and $W = W^{(1)}$ fixed from now on.
4. **Second-layer gradient descent.** Starting from $a^{(1)} = a^{(0)}$, for $t = 2, \dots, T$ set $a^{(t)} = a^{(t-1)} - \eta_t \bigl[\nabla_a \mathcal{L}(\theta^{(t-1)}) + \lambda_t a^{(t-1)}\bigr]$, where $\theta^{(t)} = (a^{(t)}, W^{(1)}, b)$.
5. **Output** the prediction function $x \mapsto \alpha + \beta \cdot x + (a^{(T)})^\top \sigma(W^{(1)} x + b)$.

With $\lambda_1 = \eta_1^{-1}$, step 2 gives $W^{(1)} = -\eta_1 \nabla_W \mathcal{L}(\theta^{(0)})$, and step 4 is gradient descent on the ridge objective $a \mapsto \mathcal{L}(a, W^{(1)}, b) + \frac{\lambda}{2} \|a\|_2^2$ when $\eta_t = \eta$ and $\lambda_t = \lambda$ for $t \ge 2$ (Section 5.1 and Appendix A.3).

## Depends on

- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

None.

## Sources

- A. Damian, J. D. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Section 2.2 and Algorithm 1 (Section 3). <https://proceedings.mlr.press/v178/damian22a.html>
