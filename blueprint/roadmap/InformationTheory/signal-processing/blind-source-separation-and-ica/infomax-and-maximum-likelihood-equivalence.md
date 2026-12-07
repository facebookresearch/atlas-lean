# Equivalence of Bell–Sejnowski Infomax and maximum-likelihood ICA

Maximizing the joint differential entropy of componentwise sigmoidally transformed linear demixing outputs (Infomax) is identical to maximizing the expected ICA log-likelihood whose postulated source densities are the derivatives of those nonlinearities.

**Theorem (Bell–Sejnowski 1995; Cardoso 1997).** Let $X$ be an $\mathbb{R}^d$-valued random vector with Lebesgue density $p_X$ and finite differential entropy $h(X) \in (-\infty, \infty)$. For each $i \in \{1, \dots, d\}$, let $g_i : \mathbb{R} \to (0, 1)$ be a continuously differentiable strictly increasing cumulative distribution function with positive density $p_i(s) = g_i'(s) > 0$. For any invertible demixing matrix $W \in \mathrm{GL}(d, \mathbb{R})$, define $Y = W X$ and $U = (g_1(Y_1), \dots, g_d(Y_d))^{\mathsf{T}} \in (0, 1)^d$. Assume $\mathbb{E}[|\log p_i(Y_i)|] < \infty$ for every $i$ and let $q_i$ denote the true marginal density of $Y_i$. Then:

1. The output differential entropy equals the expected ICA log-likelihood up to the $W$-independent constant $h(X)$:

$$
h(U) = h(X) + \log|\det W| + \sum_{i=1}^d \mathbb{E}\bigl[\log p_i((W X)_i)\bigr].
$$

2. In terms of the multi-information $I(Y_1; \dots; Y_d)$ and marginal KL divergences $D_{\mathrm{KL}}(q_i \| p_i)$,

$$
h(U) = -I(Y_1; \dots; Y_d) - \sum_{i=1}^d D_{\mathrm{KL}}(q_i \| p_i).
$$

In particular, $h(U) \le 0$, with equality if and only if the components of $Y = W X$ are mutually independent and each $Y_i$ has density $p_i$.

**Proof sketch.** The map $x \mapsto (g_1((W x)_1), \dots, g_d((W x)_d))$ is a $C^1$ diffeomorphism from $\mathbb{R}^d$ onto $(0, 1)^d$ with Jacobian determinant $|\det W| \prod_{i=1}^d g_i'((W x)_i) = |\det W| \prod_{i=1}^d p_i((W x)_i)$. Applying the change-of-variables formula for differential entropy yields part 1. Substituting $h(Y) = h(X) + \log|\det W|$ and adding and subtracting $\sum_{i=1}^d h(Y_i)$ gives $h(U) = (h(Y) - \sum_i h(Y_i)) - \sum_i \mathbb{E}[\log(q_i(Y_i)/p_i(Y_i))] = -I(Y_1; \dots; Y_d) - \sum_i D_{\mathrm{KL}}(q_i \| p_i)$.

## Depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)
- [Mutual information and marginal negentropy decomposition for whitened ICA](mutual-information-negentropy-decomposition.md)

## Proof depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)
- [Mutual information and marginal negentropy decomposition for whitened ICA](mutual-information-negentropy-decomposition.md)

## Sources

- A. J. Bell and T. J. Sejnowski, "An information-maximization approach to blind separation and blind deconvolution", *Neural Computation* 7(6) (1995), 1129–1159, [doi:10.1162/neco.1995.7.6.1129](https://doi.org/10.1162/neco.1995.7.6.1129).
- J.-F. Cardoso, "Infomax and maximum likelihood for blind source separation", *IEEE Signal Processing Letters* 4(4) (1997), 112–114, [doi:10.1109/97.566704](https://doi.org/10.1109/97.566704).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Sections 10.3–10.4, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
