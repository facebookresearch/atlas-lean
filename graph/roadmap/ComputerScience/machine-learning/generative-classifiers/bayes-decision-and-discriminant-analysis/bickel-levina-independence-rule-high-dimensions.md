# Bickel-Levina: the independence rule beats Fisher's LDA in high dimensions

When the dimension grows faster than the sample size, the worst-case error of the sample Fisher rule over the full class below tends to $1/2$, while the oracle diagonal rule has worst-case error bounded through the correlation condition number.

**Theorem (Bickel–Levina).** Fix $0<k_1\le k_2$, $c>0$ and $K_0\ge1$ independently of $p,n$. Consider two Gaussian classes $N_p(\mu_0,\Sigma)$ and $N_p(\mu_1,\Sigma)$ with equal priors, and let $\Gamma$ be the class of all triples $(\mu_0,\mu_1,\Sigma)$ satisfying these bounds: $\Delta^2=(\mu_1-\mu_0)^\top\Sigma^{-1}(\mu_1-\mu_0)\ge c^2>0$, eigenvalues of $\Sigma$ in $[k_1,k_2]\subset(0,\infty)$, and condition number of the correlation matrix $R=D^{-1/2}\Sigma D^{-1/2}$ at most $K_0$, where $D=\operatorname{diag}(\Sigma)$. Let $W(\delta)$ denote the misclassification probability on an independent test draw, averaged over the training data.

1. (Fisher rule) With $n\ge2$ independent training samples per class, the two samples independent, and $p/n\to\infty$, the sample Fisher rule using the Moore–Penrose pseudo-inverse of the pooled covariance has worst-case error over $\Gamma$ tending to $1/2$.
2. (oracle diagonal rule) The rule $\delta_D(x)=\mathbf 1\{(\mu_1-\mu_0)^\top D^{-1}(x-\tfrac{\mu_0+\mu_1}{2})>0\}$ satisfies, for every element of $\Gamma$,

$$
W(\delta_D)\le\bar\Phi\Big(\frac{\sqrt{K_0}}{1+K_0}\,c\Big),\qquad\bar\Phi=1-\Phi.
$$

The source also analyzes the sample independence rule under further conditions on the dimension and on the mean differences; that plug-in result is not restated here. Some such conditions are necessary: with identity covariance, a fixed-norm mean difference and $p=n^2$, noise in the estimated mean difference drives the error of the plug-in diagonal rule to $1/2$.

## Expansion


Part 2 is a direct computation: with $v=D^{-1/2}(\mu_1-\mu_0)$, the error of $\delta_D$ is $\bar\Phi\big(v^\top v/(2\sqrt{v^\top Rv})\big)$, and Kantorovich's inequality $(v^\top Rv)(v^\top R^{-1}v)\le\frac{(1+K_0)^2}{4K_0}(v^\top v)^2$ with $v^\top R^{-1}v=\Delta^2$ gives the bound. Part 1 constructs sequences in $\Gamma$ along which the projection onto the sample span loses the signal. The closing example compares the $\sqrt{p/n}$ size of the error in a $p$-dimensional mean estimate with the bounded signal.

For Part 2, the [oracle diagonal-to-Bayes margin ratio](oracle-diagonal-bayes-margin-ratio.md) puts both margins in correlation coordinates. Applying Kantorovich's inequality to that ratio and using the lower bound on the Mahalanobis distance gives the stated risk bound. For Part 1, the [spherical sample-span projection bound](spherical-pooled-covariance-projection-bound.md) quantifies how little of a fixed signal lies in the range used by the sample pseudoinverse. The remaining steps are to turn that projection estimate into a misclassification-risk limit for the stated sample Fisher rule and to work out the plug-in diagonal counterexample.

## Depends on

- [Linear discriminant of a class](../gaussian-discriminant-analysis/discriminant.md)
- [Naive Bayes classifier](../naive-bayes-classifiers/classify.md)

## Proof depends on

- [Linear discriminant of a class](../gaussian-discriminant-analysis/discriminant.md)
- [Naive Bayes classifier](../naive-bayes-classifiers/classify.md)
- [Ratio of the oracle diagonal and Bayes margins](oracle-diagonal-bayes-margin-ratio.md)
- [Projection onto the pooled covariance range under identity covariance](spherical-pooled-covariance-projection-bound.md)

## Sources

- P. J. Bickel and E. Levina, *Some theory for Fisher's linear discriminant function, 'naive Bayes', and some alternatives when there are many more variables than observations*, Bernoulli 10(6) (2004), main theorems on the Fisher and independence rules. <https://doi.org/10.3150/bj/1106314847>
