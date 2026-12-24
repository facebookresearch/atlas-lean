# Average binary loss of the mean classifier

For a bounded measurable representation $f:\mathcal X\to\mathbb R^d$, use the same class law $\rho$, input laws $\mathcal D_c$ and hinge or base-two logistic loss as in contrastive training. Assume the collision probability $\tau$ is less than one. The average supervised loss of the mean classifier is

$$
L_{\mathrm{sup}}^\mu(f)=
\mathbb E_{(a,b)\sim\rho^2}\!\left[
L_{\mathrm{sup}}^\mu(\{a,b\},f)\mid a\ne b\right].
$$

The expectation averages over tasks, with the two labels equally likely within each task.

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Contrastive loss with one negative sample](contrastive-one-negative-loss.md)
- [Mean classifier on a binary task](contrastive-binary-mean-classifier.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §2, Definitions 2.1 and 2.2, and the binary setting of §4.
