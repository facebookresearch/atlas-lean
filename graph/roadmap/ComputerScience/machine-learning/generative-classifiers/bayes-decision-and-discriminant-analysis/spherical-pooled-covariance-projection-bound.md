# Projection onto the pooled covariance range under identity covariance

**Lemma (Bickel–Levina, proof of Theorem 1(a), projection estimate).** Let the training data consist of $n\ge 2$ independent observations in each of two $p$-dimensional Gaussian classes with common covariance $I_p$, with the two samples independent. Let $\widehat\Sigma$ be the pooled within-class sample covariance, formed by centering each class at its sample mean, and let $P_S$ be the orthogonal projection onto its range $S$. When $p\ge 2(n-1)$, the rank is $r=2(n-1)$ almost surely. For any fixed $v\in\mathbb R^p$,

$$
\mathbb E\|P_Sv\|_2\le\sqrt{\frac{r}{p}}\,\|v\|_2,
$$

where the expectation is over the training samples.

In the spherical model, each eigenline corresponding to a positive eigenvalue is uniformly distributed. The expected squared component of $v$ along such a line is $\|v\|_2^2/p$. Summing over the $r$ eigenlines and applying Jensen's inequality gives the bound; the eigenlines need not be independent.

## Sources

- P. J. Bickel and E. Levina, *Some theory for Fisher's linear discriminant function, 'naive Bayes', and some alternatives when there are many more variables than observations*, Bernoulli 10(6) (2004), §2, sample rank observation on p. 993 and proof of Theorem 1(a), pp. 994–995, projection estimate following equation (2.8). <https://doi.org/10.3150/bj/1106314847>
