# Radon-domain characterization of bounded-norm infinite-width ReLU networks

The least weight norm needed to represent a function by an infinite-width one-hidden-layer ReLU network with a free linear unit equals a dual Radon-domain norm. In odd dimension $d$, for a Lipschitz function $f$ with $f$ and $\Delta^{(d+1)/2} f$ integrable, it is an $L^1$ norm of a derivative of the Radon transform.

**Theorem (Radon-domain norm of infinite-width ReLU networks).** For $d \ge 1$, let $g_\theta(x) = \sum_{i=1}^{k} a_i [\langle w_i, x \rangle - b_i]_+ + c$ with $\theta = (k, W, b, a, c)$ and cost $C(\theta) = \frac12 \sum_{i=1}^{k} (\|w_i\|_2^2 + a_i^2)$, which leaves the biases $b_i$ and $c$ unregularized. Define

$$
\overline{R}(f) = \lim_{\varepsilon \to 0} \, \inf\Bigl\{ C(\theta) : |g_\theta(x) - f(x)| \le \varepsilon \text{ for } \|x\| \le 1/\varepsilon, \ g_\theta(0) = f(0) \Bigr\},
$$

and let $\overline{R}_1(f)$ be the same quantity when an additional unregularized linear unit $\langle v, x \rangle$ is added to $g_\theta$. For Lipschitz $f : \mathbb{R}^d \to \mathbb{R}$ define

$$
\|f\|_{\mathcal{R}} = \sup\Bigl\{ -\gamma_d \, \bigl\langle f, (-\Delta)^{(d+1)/2} \mathcal{R}^* \psi \bigr\rangle : \psi \in \mathcal{S}(\mathbb{S}^{d-1} \times \mathbb{R}) \text{ even}, \ \|\psi\|_\infty \le 1 \Bigr\}, \qquad \gamma_d = \frac{1}{2 (2\pi)^{d-1}},
$$

where $\mathcal{R}^*$ is the dual Radon transform, and set $\|f\|_{\mathcal{R}} = +\infty$ if $f$ is not Lipschitz. Then:

1. $\overline{R}_1(f) = \|f\|_{\mathcal{R}}$ for every $f$.
2. $\overline{R}(f) < \infty$ if and only if $\|f\|_{\mathcal{R}} < \infty$, and then $\max\{ \|f\|_{\mathcal{R}}, 2\|\nabla f(\infty)\| \} \le \overline{R}(f) \le \|f\|_{\mathcal{R}} + 2\|\nabla f(\infty)\|$, where $\nabla f(\infty)$ is the average of $\nabla f$ at infinity defined in the source.
3. If $d$ is odd, $f$ is Lipschitz and $f, \Delta^{(d+1)/2} f \in L^1(\mathbb{R}^d)$, then $\overline{R}_1(f) = \gamma_d \| \partial_b^{d+1} \mathcal{R} f \|_{L^1(\mathbb{S}^{d-1} \times \mathbb{R})}$, where $\mathcal{R}$ is the Radon transform and $b$ the offset variable.

For $d = 1$ let $f$ be Lipschitz with $f'$ of finite total variation, so that the limits $f'(\pm\infty)$ exist. Then the two costs are $\overline{R}_1(f) = \int_{\mathbb{R}} |f''|$ and $\overline{R}(f) = \max\bigl( \int_{\mathbb{R}} |f''|, \, |f'(-\infty) + f'(+\infty)| \bigr)$ (the integral read as the total variation of $f'$). For $f(x) = x$ these give $\overline{R}_1(f) = 0$, because the free linear unit represents $f$, and $\overline{R}(f) = 2$, because $x = [x]_+ - [-x]_+$.

## Expansion

For an infinite-width network $f(x) = \int ([\langle w, x \rangle - b]_+ - [-b]_+) \, \alpha(w, b) + \langle v, x \rangle + c$ the Laplacian is $\Delta f = \mathcal{R}^* \alpha$. The dual Radon transform sees only the even part of $\alpha$, because opposite ridges can cancel: $[\langle w, x \rangle - b]_+ - [-\langle w, x \rangle + b]_+$ is affine. So the inversion formula recovers the even part, $\alpha_{\mathrm{even}} = -\gamma_d \mathcal{R}\{(-\Delta)^{(d+1)/2} f\}$; with the free linear unit the odd part can be taken to be zero, and the cost is the $L^1$ norm of $\alpha_{\mathrm{even}}$; the dual definition of $\|f\|_{\mathcal{R}}$ extends this to nonsmooth Lipschitz $f$. Homogeneity of the ReLU turns the squared weight cost into the $\ell^1$ norm of the outer weights with unit inner weights. Without the linear unit, an affine part must be produced by pairs of opposite ReLUs, which accounts for the term $2\|\nabla f(\infty)\|$. Pages needed: the Radon transform, its dual and the inversion formula, the homogeneity rescaling lemma, the dual characterization of the norm, and the univariate case.

## Depends on

- [Barron norm](../../supervised-learning/two-layer-neural-networks-and-barron-space/barron-norm.md)

## Proof depends on

- [Barron norm](../../supervised-learning/two-layer-neural-networks-and-barron-space/barron-norm.md)

## Sources

- G. Ongie, R. Willett, D. Soudry and N. Srebro, *A function space view of bounded norm infinite width ReLU nets: the multivariate case*, International Conference on Learning Representations (ICLR 2020), 2020; numbering of arXiv:1910.01635v1, Definition 1, Theorems 1 and 2 and Proposition 1. <https://arxiv.org/abs/1910.01635v1>
- P. Savarese, I. Evron, D. Soudry and N. Srebro, *How do infinite width bounded norm networks look in function space?*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 2667-2690, 2019; numbering of arXiv:1902.05040v1, Theorem 1. <https://arxiv.org/abs/1902.05040v1>
