# Generalization bound for contrastive loss with one negative

Let $\mathcal F$ be a nonempty class of measurable representations into $\mathbb R^d$ bounded in Euclidean norm by $R>0$. For hinge or base-two logistic loss, let $\hat f$ minimize the empirical contrastive loss over $\mathcal F$ on $M\ge1$ independent latent-class triples $S$. Assume the minimizer exists and the random quantities involved are measurable.

There is an absolute constant $C>0$, independent of $\mathcal F$, $d$, $R$, $M$, $\delta$, $\rho$ and the laws $\mathcal D_c$, with the following property. For $0<\delta\le1/2$, with probability at least $1-\delta$ over $S$, simultaneously for all $f\in\mathcal F$,

$$
L_{\mathrm{un}}(\hat f)\le L_{\mathrm{un}}(f)+\mathrm{Gen}_M,
\qquad
\mathrm{Gen}_M=C\left(
\frac{R\,\mathcal R_S(\mathcal F)}{M}
+ R^2\sqrt{\frac{\log(1/\delta)}{M}}
\right).
$$

Here $\mathcal R_S$ is the unnormalized Rademacher average on the triples and $\log$ is the natural logarithm.

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Contrastive loss with one negative sample](contrastive-one-negative-loss.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Rademacher average on contrastive triples](contrastive-rademacher-average.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [Hoeffding's inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)
- [Vector contraction for Rademacher averages](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/vector-contraction-for-rademacher-averages.md)
- [Kirszbraun extension theorem for Hilbert spaces](../../../../Analysis/hilbert-spaces/kirszbraun-theorem/kirszbraun.md)

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §4.1, Lemma 4.2 and the rate in Theorem 4.1; [supplement](https://proceedings.mlr.press/v97/saunshi19a/saunshi19a-supp.pdf), §A.3, Lemma A.2 at $k=1$, equations (15) to (20) and Theorem A.3.
