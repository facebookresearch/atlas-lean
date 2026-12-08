# Bartlett–Foster–Telgarsky spectrally normalized margin bound

For depth-$L$ feedforward networks with Lipschitz activations, covering-number Rademacher analysis yields a width-independent margin generalization bound controlled by the spectral complexity $(\prod_i \rho_i s_i)(\sum_i (b_i/s_i)^{2/3})^{3/2}$.

Let $L \ge 1$ be the depth of a feedforward neural network $F_{\mathcal{A}} : \mathbb{R}^d \to \mathbb{R}^k$ defined by $x \mapsto \sigma_L(A_L \cdots \sigma_1(A_1 x)\cdots)$, where each activation $\sigma_i$ is $\rho_i$-Lipschitz with $\sigma_i(0) = 0$ and each layer has a fixed reference matrix $M_i$ (for instance $0$ or the identity).

For any weight tuple $\mathcal{A} = (A_1, \dots, A_L)$ with nonzero spectral norms $s_i = \|A_i\|_\sigma > 0$ and $b_i = \|A_i^\top - M_i^\top\|_{2,1}$, define its **spectral complexity**

$$
R_{\mathcal{A}} = \left( \prod_{i=1}^{L} \rho_i s_i \right) \left( \sum_{i=1}^{L} \left( \frac{b_i}{s_i} \right)^{2/3} \right)^{3/2}.
$$

For an i.i.d. sample $S = \{(x_j, y_j)\}_{j=1}^n$ with data matrix $X \in \mathbb{R}^{n \times d}$, maximum layer width $W$, and confidence $\delta \in (0, 1)$, with probability at least $1 - \delta$ simultaneously for every margin $\gamma > 0$ and every network $F_{\mathcal{A}}$ (Bartlett, Foster, and Telgarsky, Theorem 1.1):

$$
\Pr_{(x,y)}\bigl[\arg\max_j F_{\mathcal{A}}(x)_j \ne y\bigr] \le \hat{\mathcal{R}}_{\gamma}(F_{\mathcal{A}}) + \tilde{O}\!\left( \frac{\|X\|_F \, R_{\mathcal{A}}}{\gamma n} \ln W + \sqrt{\frac{\ln(1/\delta)}{n}} \right),
$$

where $\hat{\mathcal{R}}_\gamma$ is the empirical $\gamma$-ramp margin loss. The bound depends on layer width $W$ only logarithmically.

## Depends on

- [Expected risk](../../rademacher-and-margin-bounds/risk.md)
- [Empirical risk](../../rademacher-and-margin-bounds/empirical-risk.md)
- [Fixed-margin Rademacher generalization bound](../../rademacher-and-margin-bounds/fixed-margin-rademacher-bound.md)

## Proof depends on

- [Expected risk](../../rademacher-and-margin-bounds/risk.md)
- [Empirical risk](../../rademacher-and-margin-bounds/empirical-risk.md)
- [Fixed-margin Rademacher generalization bound](../../rademacher-and-margin-bounds/fixed-margin-rademacher-bound.md)

## Expansion

A complete expansion formalizes the inductive covering-number proof of Bartlett, Foster, and Telgarsky (2017):

1. **Maurey empirical log-covering bound for matrix products (Lemma 3.2).** Bound the log $\ell_2$ covering number $\ln \mathcal{N}(\mathcal{F}_b, \varepsilon, \|\cdot\|_2)$ (for $\|A^\top\|_{2,1} \le b$) by $O(b^2 \|X\|_F^2 \varepsilon^{-2} \ln(2 W^2))$ via Maurey's sparsification lemma.
2. **Layer-by-layer covering induction.** Propagate per-layer covering scales $\varepsilon_1, \dots, \varepsilon_L$ through $\rho_i s_i$-Lipschitz layers and optimize the scale allocation via Hölder's inequality to obtain the $(2/3, 3/2)$ spectral complexity $R_{\mathcal{A}}$.
3. **Dudley entropy integral and union bound over norms and margins.** Integrate the log covering number via Dudley's chaining bound and apply a union bound over dyadic grids of $(s_i, b_i, \gamma)$.

## Sources

- P. L. Bartlett, D. J. Foster, and M. Telgarsky, *Spectrally-normalized margin bounds for neural networks*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Theorem 1.1 and Lemma A.7. <https://proceedings.neurips.cc/paper/2017/hash/b22b257ad0519d4500539da3c8bcf4dd-Abstract.html>
