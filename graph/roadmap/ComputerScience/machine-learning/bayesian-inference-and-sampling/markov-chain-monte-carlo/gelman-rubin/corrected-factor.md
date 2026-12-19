# Gelman–Rubin corrected potential scale reduction factor

For $m\ge 2$ chains with $n\ge 2$ retained real observations each, use the chain means $\bar x_{i\cdot}$, grand mean $\bar x_{\cdot\cdot}$, chain variances $s_i^2$, mean squares $W,B$ and variance estimate $\widehat\sigma^2$. The corrected squared scale is

$$\widehat V=\widehat\sigma^2+\frac{B}{mn}.$$

For real vectors $u,v$ of length $m$, write $C(u,v)=\frac1{m-1}\sum_{i=1}^m(u_i-\bar u)(v_i-\bar v)$, where bars denote arithmetic means. Put $q=(s_i^2)_{i=1}^m$, $b=(\bar x_{i\cdot})_{i=1}^m$ and $c=(\bar x_{i\cdot}^2)_{i=1}^m$. The estimated variance of $\widehat V$ (written $\widehat{\mathrm{var}}(\widehat V)$ by Gelman and Rubin) is

$$D=\left(\frac{n-1}{n}\right)^2\frac{C(q,q)}m+\left(\frac{m+1}{mn}\right)^2\frac{2B^2}{m-1}+\frac{2(m+1)(n-1)}{mn^2}\frac nm\bigl(C(q,c)-2\bar x_{\cdot\cdot}\,C(q,b)\bigr).$$

For $D>0$ set the degrees of freedom $\mathrm{df}=2\widehat V^2/D$. With $W>0$ and $\mathrm{df}>2$, the potential scale reduction factor with the Student-$t$ correction is

$$\sqrt{\widehat R}=\sqrt{\frac{\widehat V}{W}\frac{\mathrm{df}}{\mathrm{df}-2}}.$$

## Depends on

- [Gelman–Rubin variance estimate](variance-estimate.md)
- [Sample mean of the first N terms of a sequence](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sample-mean.md)
- [Unbiased sample covariance matrix](../../../../../Probability/linear-models-multivariate/principal-component-analysis/sample-cov.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- A. Gelman and D. B. Rubin, [*Inference from Iterative Simulation Using Multiple Sequences*](https://sites.stat.columbia.edu/gelman/research/published/itsim.pdf), Statistical Science 7 (1992), 457–472 (published article, Gelman’s Columbia copy), §2.2, p. 461, steps 5–6 and (4) for the variance estimate, degrees of freedom and correction; §3.4, p. 463, (12) for the squared scale; §3.5, p. 464, discussion of (17)–(18) for the sample covariances.
