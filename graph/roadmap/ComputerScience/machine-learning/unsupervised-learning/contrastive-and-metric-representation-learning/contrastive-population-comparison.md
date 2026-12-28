# Population contrastive bound for the mean classifier

Let $\mathcal F$ be a class of measurable representations $f:\mathcal X\to\mathbb R^d$ with $\|f(x)\|_2\le R$ for all $f,x$, where $R>0$. Draw one negative sample under the latent-class law with collision probability $\tau<1$. Use the same hinge or base-two logistic loss $\ell$ for the contrastive triple and the binary mean classifier. For every $f\in\mathcal F$,

$$
L_{\mathrm{sup}}^\mu(f)\le
\frac{L_{\mathrm{un}}(f)-\tau\ell(0)}{1-\tau},
\qquad \ell(0)=1.
$$

Here the task law is $\rho^2$ conditioned on unequal classes. The labels within each task are uniform.

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Contrastive loss with one negative sample](contrastive-one-negative-loss.md)
- [Mean classifier on a binary task](contrastive-binary-mean-classifier.md)
- [Average binary loss of the mean classifier](contrastive-average-binary-loss.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Convexity of the softplus function](../../supervised-learning/logistic-regression-and-support-vector-machines/convex-on-log-one-add-exp.md)
- Convexity of the hinge loss $v\mapsto\max\{0,1-v\}$, a maximum of two affine functions.

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §2, loss conventions and Definitions 2.1 to 2.3, and §4.1, Lemma 4.3 and its proof.
