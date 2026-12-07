# Mutual information and marginal negentropy decomposition for whitened ICA

For any orthogonal rotation $Y = W Z$ of a whitened random vector $Z$, the multi-information among the coordinates of $Y$ equals the constant joint negentropy $J(Z)$ minus the sum of the marginal negentropies $\sum_i J(Y_i)$.

**Theorem (Comon 1994).** Let $Z$ be a whitened $\mathbb{R}^d$-valued random vector ($\mathbb{E}[Z] = 0$, $\operatorname{Cov}(Z) = I_d$) with Lebesgue density and finite differential entropy $h(Z) \in (-\infty, \infty)$, and let $W = [w_1, \dots, w_d]^{\mathsf{T}} \in O(d)$ be orthogonal with rows $w_1^{\mathsf{T}}, \dots, w_d^{\mathsf{T}}$, setting $Y = W Z = (Y_1, \dots, Y_d)^{\mathsf{T}}$ ($Y_i = w_i^{\mathsf{T}} Z$). Assume each marginal $Y_i$ has finite differential entropy $h(Y_i) \in (-\infty, \infty)$. Define the multi-information (joint mutual information)

$$
I(Y_1; \dots; Y_d) = D_{\mathrm{KL}}\!\left(P_Y \;\middle\|\; \bigotimes_{i=1}^d P_{Y_i}\right) = \sum_{i=1}^d h(Y_i) - h(Y).
$$

Then

$$
I(Y_1; \dots; Y_d) = J(Z) - \sum_{i=1}^d J(Y_i).
$$

Consequently, $I(Y_1; \dots; Y_d) \ge 0$ vanishes if and only if $P_Y = \bigotimes_{i=1}^d P_{Y_i}$ (mutual independence of $Y_1, \dots, Y_d$), and minimizing $I(Y_1; \dots; Y_d)$ over $W \in O(d)$ is equivalent to maximizing the sum of marginal negentropies $\sum_{i=1}^d J(w_i^{\mathsf{T}} Z)$.

**Proof sketch.** Since $W \in O(d)$, $|\det W| = 1$ and $\operatorname{Cov}(Y) = W I_d W^{\mathsf{T}} = I_d$, so each $Y_i$ has unit variance and $h(Y_{\mathrm{gauss}}) = \frac{d}{2}\log(2\pi e) = \sum_{i=1}^d h(Y_{i,\mathrm{gauss}})$. Also $h(Y) = h(Z) + \log|\det W| = h(Z)$ and $J(Y) = J(Z)$ by orthogonal invariance. Therefore

$$
I(Y_1; \dots; Y_d) = \sum_{i=1}^d h(Y_i) - h(Y) = \sum_{i=1}^d \bigl(h(Y_{i,\mathrm{gauss}}) - J(Y_i)\bigr) - \bigl(h(Y_{\mathrm{gauss}}) - J(Y)\bigr) = J(Z) - \sum_{i=1}^d J(Y_i).
$$

Nonnegativity and the zero-characterization $D_{\mathrm{KL}}(P_Y \| \bigotimes_{i=1}^d P_{Y_i}) = 0 \iff P_Y = \bigotimes_{i=1}^d P_{Y_i}$ follow directly from Gibbs' inequality for KL divergence on $\mathbb{R}^d$.

## Depends on

- [Negentropy of a continuous random vector](negentropy.md)
- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)

## Proof depends on

- [Negentropy of a continuous random vector](negentropy.md)
- [Nonnegativity and invertible affine invariance of negentropy](negentropy-nonnegativity-and-affine-invariance.md)
- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Mutual information vanishes exactly under independence](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information-to-measure-eq.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 3.1, Equations (3.4)–(3.5), [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 10.2, Equation (10.12), [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
