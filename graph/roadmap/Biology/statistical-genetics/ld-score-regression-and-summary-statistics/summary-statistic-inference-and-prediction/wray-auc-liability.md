# AUC of a genetic risk predictor from liability-scale variance explained

Under the liability-threshold model, the AUC of a positively oriented, normally distributed genetic predictor is an explicit normal orthant probability determined by the prevalence and the liability variance it explains; a moment-matched normal approximation gives a closed form.

Let liability $L$ be standard normal with threshold $t$ and prevalence $K=1-\Phi(t)\in(0,1)$, let a standardized predictor $\hat G$ be jointly normal with $L$ with $\operatorname{Corr}(\hat G,L)=\sqrt{h^2}$, $h^2\in(0,1)$ (orientation chosen so this is positive), let $i=\varphi(t)/K$ and $v=-\varphi(t)/(1-K)$, and let $(\hat G_1,L_1),(\hat G_2,L_2)$ be independent copies.

**Theorem (Wray, Yang, Goddard and Visscher, 2010).** Under the hypotheses above the AUC and its moment-matched approximation are

$$
\mathrm{AUC}=\frac{\Pr(\hat G_1-\hat G_2>0,\ L_1>t,\ L_2\le t)}{K(1-K)},\qquad \mathrm{AUC}\approx\Phi\!\left(\frac{\sqrt{h^2}\,(i-v)}{\sqrt{2-h^2\bigl(i(i-t)+v(v-t)\bigr)}}\right),
$$

where the approximation replaces the conditional laws of $\hat G$ in cases and controls by normals with means $\sqrt{h^2}\,i$, $\sqrt{h^2}\,v$ and variances $1-h^2i(i-t)$, $1-h^2v(v-t)$. It is not exact: as $h^2\to1$ the exact AUC tends to one while the approximation stays below one.

## Depends on

None.

## Proof depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [Liability-scale R² of a jointly Gaussian score from its observed R²](../liability-scale-heritability-from-ld-score-regre/corr-sq-liability-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Liability model and predictor distribution in cases and controls.
2. AUC as probability that a case outscores a control.
3. Closed form and the heritability ceiling.

## Sources

- [N. R. Wray, J. Yang, M. E. Goddard and P. M. Visscher, *The genetic interpretation of area under the ROC curve in genomic profiling*, PLoS Genetics 6 (2010), e1000864](https://doi.org/10.1371/journal.pgen.1000864)
