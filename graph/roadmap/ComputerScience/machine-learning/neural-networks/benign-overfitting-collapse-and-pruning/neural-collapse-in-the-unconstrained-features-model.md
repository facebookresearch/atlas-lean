# Neural collapse in the unconstrained features model

For regularized cross-entropy over free last-layer features of dimension $p$ and a linear classifier with $K$ balanced classes, every global minimizer is collapsed if $p \ge K$, and when its classifier $W$ is nonzero, the normalized rows of $W$ form a regular simplex in their $(K-1)$-dimensional span; if $p > K$, all other critical points are strict saddles.

**Theorem (neural collapse in the unconstrained features model).** Let $K \ge 2$ classes have $n$ examples each, with free features $H = (h_{k,i}) \in \mathbb{R}^{p \times K n}$, classifier $W \in \mathbb{R}^{K \times p}$ with rows $w_k$, and bias $b \in \mathbb{R}^K$, and let

$$
f(W, H, b) = \frac{1}{K n} \sum_{k=1}^{K} \sum_{i=1}^{n} \mathcal{L}_{\mathrm{CE}}\bigl( W h_{k,i} + b, e_k \bigr) + \frac{\lambda_W}{2} \|W\|_F^2 + \frac{\lambda_H}{2} \|H\|_F^2 + \frac{\lambda_b}{2} \|b\|_2^2
$$

with $\lambda_W, \lambda_H > 0$ and $\lambda_b \ge 0$.

1. If $p \ge K$, then every global minimizer $(W^*, H^*, b^*)$ satisfies $\|w^*_1\| = \cdots = \|w^*_K\|$; $h^*_{k,i} = \sqrt{\lambda_W / (\lambda_H n)} \, w^*_k$ for all $k, i$ (within-class collapse); $\sum_{k} w^*_k = 0$; and $b^* = \beta \mathbf{1}$ for a scalar $\beta$, with $\beta = 0$ when $\lambda_b > 0$. If moreover $W^* \ne 0$, the normalized rows form a regular simplex in their $(K-1)$-dimensional span: $\langle w^*_k, w^*_{k'} \rangle = -\frac{1}{K-1} \|w^*_1\|^2$ for $k \ne k'$. For $K > 2$ they are an equiangular tight frame of this span, the simplex equiangular tight frame, and for $K = 2$ a pair of opposite vectors. They are not a frame of $\mathbb{R}^p$, because they add up to zero and $p \ge K$.
2. If $p > K$, every local minimizer of $f$ is a global minimizer, and every critical point that is not a local minimizer has a direction of strictly negative curvature.

The common norm $\|w^*_1\|$ is determined by the one-dimensional problem obtained by inserting this structure into $f$; when $\sqrt{\lambda_W \lambda_H}$ is large compared with the gain in cross-entropy, that problem is minimized at zero and $W^* = 0$, $H^* = 0$ is the global minimizer, which is collapsed but has no frame geometry.

## Expansion

The global analysis lower-bounds the cross-entropy by a convex function of the logit matrix via Jensen's inequality, bounds the two regularizers jointly by the arithmetic–geometric mean inequality, and shows that equality forces the collapsed simplex structure; the scale is then fixed by a scalar problem, whose minimizer may be zero. The landscape analysis relates the nonconvex problem to a convex nuclear-norm-regularized problem through $\|Z\|_* = \min_{Z = W H} \tfrac12(\|W\|_F^2 + \|H\|_F^2)$ and builds negative-curvature directions at non-global critical points. Pages needed: the regular simplex as an equiangular tight frame of its span, the cross-entropy lower bound, the nuclear-norm variational identity, and the strict-saddle construction.

## Depends on

- [Equiangular tight frames and Gerzon's upper bound](../../transformers-and-language-models/mechanistic-interpretability/equiangular-tight-frames-and-gerzon-bound.md)

## Proof depends on

- [Equiangular tight frames and Gerzon's upper bound](../../transformers-and-language-models/mechanistic-interpretability/equiangular-tight-frames-and-gerzon-bound.md)

## Sources

- Z. Zhu, T. Ding, J. Zhou, X. Li, C. You, J. Sulam and Q. Qu, *A geometric analysis of neural collapse with unconstrained features*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 2021; numbering of arXiv:2105.02375v1, Theorems 3.1 and 3.2. <https://arxiv.org/abs/2105.02375v1>
- V. Papyan, X. Y. Han and D. L. Donoho, *Prevalence of neural collapse during the terminal phase of deep learning training*, Proceedings of the National Academy of Sciences 117(40), 24652-24663, 2020, Definitions NC1-NC4. <https://doi.org/10.1073/pnas.2015509117>
