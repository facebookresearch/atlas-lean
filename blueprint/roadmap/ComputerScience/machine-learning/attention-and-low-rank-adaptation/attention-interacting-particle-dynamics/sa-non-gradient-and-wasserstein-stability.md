# Weighted-metric structure and Dobrushin Wasserstein stability of normalized self-attention

Normalized self-attention is a gradient flow of the interaction energy only with respect to a state-dependent row-weighted metric rather than the unweighted round metric, and its mean-field continuity equation satisfies Dobrushin $W_2$ stability with exponential growth constant.

Let $d \ge 2$ and $\beta > 0$, and consider the identity-value normalized self-attention (SA) system on $(\mathbb{S}^{d-1})^n$ and its mean-field continuity equation on $\mathcal{P}(\mathbb{S}^{d-1})$.

1. **Weighted-metric gradient structure.** Writing $E_\beta(x) = \frac{1}{2\beta n^2} \sum_{i, j=1}^n e^{\beta \langle x_i, x_j \rangle}$, the identity-value SA ODE satisfies $\dot{x}_i = \frac{n^2}{Z_{\beta, i}(x)} \nabla_{x_i} E_\beta(x)$, so SA is the gradient ascent flow of $E_\beta$ with respect to the state-dependent weighted product metric $\bigoplus_{i=1}^n (Z_{\beta, i}(x) / n^2) g_{\mathbb{S}^{d-1}}$ rather than the unweighted product round metric (in particular, $E_\beta$ is strictly increasing along every non-stationary SA trajectory because $\dot{E}_\beta = \sum_{i=1}^n \frac{Z_{\beta, i}(x)}{n^2} \|\dot{x}_i\|_2^2 \ge 0$). Replacing softmax with Sinkhorn doubly stochastic normalization (Sander et al., 2022) restores symmetric interaction weights.

2. **Dobrushin $W_2$ Lipschitz stability.** Because $(x, \mu) \mapsto \mathcal{X}_{\mathrm{SA}}[\mu](x)$ is globally Lipschitz in $x \in \mathbb{S}^{d-1}$ and in $\mu \in (\mathcal{P}(\mathbb{S}^{d-1}), W_2)$ with constant $L(\beta) < \infty$ depending only on $\beta$, the SA continuity equation admits a unique global weak solution from every $\mu_0 \in \mathcal{P}(\mathbb{S}^{d-1})$, and any two solutions $\mu_t, \nu_t$ satisfy

$$
W_2(\mu_t, \nu_t) \le e^{C(\beta) t}\, W_2(\mu_0, \nu_0), \qquad t \ge 0,
$$

for an explicit growth constant $C(\beta) > 0$ depending only on $\beta$.

## Depends on

- [Mean-field continuity equation for self-attention](self-attention-continuity-equation.md)
- [Unnormalized self-attention as a spherical Wasserstein-2 gradient flow](usa-wasserstein-gradient-flow.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Mean-field continuity equation for self-attention](self-attention-continuity-equation.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.3 and Section 3.1. <https://doi.org/10.1090/bull/1863>
- M. E. Sander, P. Ablin, M. Blondel, and G. Peyré, *Sinkformers: transformers with doubly stochastic attention*, Proceedings of the 25th International Conference on Artificial Intelligence and Statistics (AISTATS 2022), PMLR 151, 3515–3530, Section 3. <https://proceedings.mlr.press/v151/sander22a.html>
