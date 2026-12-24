# Contrastive loss with one negative sample

Let $\mathcal F$ be a nonempty class of measurable representations $f:\mathcal X\to\mathbb R^d$ with $\|f(x)\|_2\le R$ for all $f,x$, where $R>0$. Fix one margin loss for both training and classification: hinge $\ell(v)=\max\{0,1-v\}$ or logistic $\ell(v)=\log_2(1+\exp(-v))$.

For a latent-class triple $z=(x,x^+,x^-)$, define

$$
q_f(z)=\ell\big(f(x)^\top(f(x^+)-f(x^-))\big).
$$

The population loss and the empirical loss on $M\ge1$ independent triples $S=(z_j)_{j=1}^M$ from this law are

$$
L_{\mathrm{un}}(f)=\mathbb E_z q_f(z),\qquad
\widehat L_{\mathrm{un}}(f)=\frac1M\sum_{j=1}^M q_f(z_j).
$$

An empirical minimizer is any $\hat f\in\mathcal F$ attaining the minimum of $\widehat L_{\mathrm{un}}$ on $\mathcal F$.

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)

## Proof depends on

None.

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §2, representation class, margin losses and Definition 2.3, equations (5) and (6) and the minimization following them; §4, $k=1$.
