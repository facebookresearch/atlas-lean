# Montgomery–Vaughan weighted Hilbert inequality

There is an absolute constant $C>0$ with the following property. Let $(\lambda_r)_{r\in I}$ be distinct real frequencies indexed by a finite set. Let the real weights $\delta_r$ be positive and satisfy $\delta_r\le |\lambda_r-\lambda_s|$ whenever $s\ne r$. For any complex families $(x_r)$ and $(z_r)$,

$$
\left|\sum_{r\ne s}\frac{x_r\overline{z_s}}{\lambda_r-\lambda_s}\right|
\le C\left(\sum_r\frac{|x_r|^2}{\delta_r}\right)^{1/2}
     \left(\sum_s\frac{|z_s|^2}{\delta_s}\right)^{1/2}.
$$

The sum is over ordered distinct pairs. The inequality uses local frequency spacing, not the kernel $1/(m+n+2)$ of the classical finite Hilbert inequality.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Operator norm of the Hilbert matrix with local gap weights](weighted-hilbert-matrix-norm.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Termwise comparison of finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Hilbert’s inequality*, Journal of the London Mathematical Society, 1974, Theorem 2 (diagonal form) (not read; unverified).
- Levent Alpöge and Ralph Furman, [*More than two thirds of the zeta zeros are simple and on the critical line*](https://arxiv.org/abs/2608.13637v2),
  arXiv:2608.13637v2 (2026), p. 5, Lemma 2.2 and its proof. The lemma takes $\delta_r$ equal to the nearest-neighbor gap and uses $C=3\pi/2$.
- Anthropic, [weighted bilinear interface](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Hypotheses.lean#L98-L111) (not read; unverified) and [formalized absolute-constant bound](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/MV/Final.lean#L10-L31) (not read; unverified).
