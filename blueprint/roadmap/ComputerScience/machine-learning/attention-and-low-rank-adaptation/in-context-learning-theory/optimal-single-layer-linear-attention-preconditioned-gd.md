# Global minimizers of single-layer linear attention implement preconditioned GD

For Gaussian linear regression prompts, optimal single-layer linear self-attention weights implement one step of preconditioned gradient descent with explicit covariance-aware step matrix $\Gamma^*$.

Consider the in-context linear regression model with i.i.d. covariates $x_1, \dots, x_n, x_{\mathrm{query}} \sim \mathcal{N}(0, \Sigma)$ ($\Sigma \succ 0$), prior $w \sim \mathcal{N}(0, I_d)$, and $y_i = \langle w, x_i \rangle + \varepsilon_i$ with independent noise $\varepsilon_i \sim \mathcal{N}(0, \sigma^2)$. Minimize the population risk $\mathcal{R}_{\mathrm{ICL}}(P, Q)$ over single-layer linear self-attention parameterizations outputting $\hat{y}_{\mathrm{query}} = (\Gamma h)^\top x_{\mathrm{query}}$ where $h = \frac{1}{n} \sum_{i=1}^n y_i x_i$.

1. **Noiseless anisotropic covariates ($\sigma = 0$, general $\Sigma \succ 0$; Ahn et al., Theorem 1).** Setting

    $$
    \Gamma^* = \left( \frac{n + 1}{n} \Sigma + \frac{\operatorname{tr}(\Sigma)}{n} I_d \right)^{-1}
    $$

    (implemented by $W_K^\top W_Q$ carrying $\Gamma^*$ up to scalar rescaling) achieves a global minimum of the single-layer linear attention population risk, implementing one step of preconditioned gradient descent from $w_0 = 0$.

2. **Isotropic noisy covariates ($\Sigma = I_d$, $\sigma > 0$; Mahankali, Hashimoto, and Ma, Theorem 1).** For $\Sigma = I_d$ and positive noise variance $\sigma^2 > 0$, the global minimizers of the single-layer linear attention risk implement one step of isotropic gradient descent with optimal step size

    $$
    \eta^* = \frac{n}{n + d + 1 + \sigma^2}.
    $$

3. **Anisotropic covariates with matched inverse-covariance prior (Mahankali, Hashimoto, and Ma, Theorem 2).** When $x_i \sim \mathcal{N}(0, \Sigma)$ and the task prior is $w \sim \mathcal{N}(0, \Sigma^{-1})$ with $\sigma > 0$, global minimizers implement one step of preconditioned gradient descent with preconditioner $\Sigma^{-1}$ up to scalar scaling.

## Depends on

- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Single-layer linear self-attention implements one step of gradient descent](linear-self-attention-implements-one-step-gd.md)

## Proof depends on

- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Single-layer linear self-attention implements one step of gradient descent](linear-self-attention-implements-one-step-gd.md)

## Sources

- K. Ahn, X. Cheng, H. Daneshmand, and S. Sra, *Transformers learn to implement preconditioned gradient descent for in-context learning*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), Theorem 1 (Equation (6)). <https://proceedings.neurips.cc/paper_files/paper/2023/hash/8ed3d610ea4b68e7afb30ea7d01422c6-Abstract-Conference.html>
- A. Mahankali, T. B. Hashimoto, and T. Ma, *One step of gradient descent is provably the optimal in-context learner with one layer of linear self-attention*, Twelfth International Conference on Learning Representations (ICLR 2024), Theorems 1 and 2. <https://proceedings.iclr.cc/paper_files/paper/2024/hash/87f476af4053961667c2c08e9f4b850e-Abstract-Conference.html>
