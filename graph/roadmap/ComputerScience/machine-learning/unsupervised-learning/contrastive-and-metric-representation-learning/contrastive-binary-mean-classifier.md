# Mean classifier on a binary task

Let $T=\{a,b\}$ consist of two distinct latent classes and let $f:\mathcal X\to\mathbb R^d$ be a bounded measurable representation. The mean classifier uses the matrix $W^\mu$ whose row for $c\in T$ is $\mu_c^\top$, where

$$
\mu_c=\mathbb E_{x\sim\mathcal D_c} f(x).
$$

For label $y\in T$, let $y'$ be the other class. With the same hinge or base-two logistic loss $\ell$ as in training, the supervised loss of the scores $W^\mu f(x)$ is

$$
L_{\mathrm{sup}}^\mu(T,f)=
\mathbb E_{y\ \mathrm{uniform\ on}\ T,\ x\sim\mathcal D_y}
\ell\big(f(x)^\top(\mu_y-\mu_{y'})\big).
$$

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Contrastive loss with one negative sample](contrastive-one-negative-loss.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §2, equation (3), the supervised loss before equation (4) and Definition 2.1; §4, binary tasks.
