# A universal law of robustness via isoperimetry

Any function in a smoothly parameterized class with p parameters that fits n noisy high-dimensional data points below the noise level must have Lipschitz constant at least of order sqrt(n d / p), so smooth interpolation needs many parameters.

**Theorem (universal law of robustness).** Let $(x_i, y_i)_{i \le n}$ be i.i.d. in $\mathbb{R}^d \times [-1, 1]$. Say that a probability measure $\mu$ on $\mathbb{R}^d$ satisfies $c$-isoperimetry if for every bounded $L$-Lipschitz $f : \mathbb{R}^d \to \mathbb{R}$ and $t \ge 0$, $\mathbb{P}_{x \sim \mu}\bigl( |f(x) - \mathbb{E} f| \ge t \bigr) \le 2 e^{-d t^2 / (2 c L^2)}$. Let $\mathcal{F} = \{ f_w : w \in \mathcal{W} \}$ be a class of functions $\mathbb{R}^d \to \mathbb{R}$ with $\mathcal{W} \subset \mathbb{R}^p$ of diameter at most $W$ and $\|f_{w_1} - f_{w_2}\|_\infty \le J \|w_1 - w_2\|$. Fix $\varepsilon, \delta \in (0, 1)$ and $L > 0$. Assume:

1. the covariate law is a mixture $\mu = \sum_{\ell=1}^{k} \alpha_\ell \mu_\ell$ of measures satisfying $c$-isoperimetry, with $\alpha_\ell \ge 0$, $\sum_\ell \alpha_\ell = 1$ and $10^4 k \log(8k/\delta) \le n \varepsilon^2$;
2. the expected conditional variance of the labels is $\sigma^2 = \mathbb{E}_\mu[\operatorname{Var}(y \mid x)] > 0$;
3. $d \ge C_1 c L^2 \sigma^2 / \varepsilon^2$.

There are absolute constants $C_1, C_2$ such that, with probability at least $1 - \delta$ over the data, every $f \in \mathcal{F}$ with $\operatorname{Lip}(f) \le L$ and

$$
\frac1n \sum_{i=1}^{n} (f(x_i) - y_i)^2 \le \sigma^2 - \varepsilon
$$

satisfies

$$
\operatorname{Lip}(f) \ge \frac{\varepsilon}{\sigma \sqrt{C_2 c}} \sqrt{ \frac{n d}{p \log(1 + 60 W J \varepsilon^{-1}) + \log(4/\delta)} } .
$$

If every $w \in \mathcal{W}$ is $s$-sparse, $p$ in the denominator can be replaced by $s \log p$. Boundedness of the functions is not needed: replacing $f$ by its clipping to $[-1, 1]$ does not increase the empirical loss, since $y_i \in [-1, 1]$, nor the Lipschitz constant, nor the parametrization constant $J$.

## Expansion

For a fixed function, isoperimetry implies that $f(x_i) - \mathbb{E}[f(x_i)]$ is sub-Gaussian with variance proxy of order $c\operatorname{Lip}(f)^2/d$, so the correlation $\frac1n \sum_i f(x_i)(y_i - \mathbb{E}[y_i \mid x_i])$ that a fit below the noise level requires is unlikely unless $\operatorname{Lip}(f)^2 \gtrsim n d / \log(1/\text{probability})$. A union bound over a net of the parameter set of size $(1 + 60WJ/\varepsilon)^p$, using the $J$-Lipschitz parametrization, gives the result; mixtures are handled component by component, which costs the condition on $k$. Pages needed: isoperimetry and Lipschitz concentration, the noise-correlation lemma, the clipping reduction, nets of Lipschitz-parametrized classes, and the union bound.

## Depends on

- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](../certified-neural-network-verification/spectral-product-lipschitz-upper-bound.md)

## Proof depends on

- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](../certified-neural-network-verification/spectral-product-lipschitz-upper-bound.md)

## Sources

- S. Bubeck and M. Sellke, *A universal law of robustness via isoperimetry*, Journal of the ACM 70(2), Article 10, 2023, Theorem 4, with numbering as in arXiv:2105.12806v4. <https://doi.org/10.1145/3578580>
