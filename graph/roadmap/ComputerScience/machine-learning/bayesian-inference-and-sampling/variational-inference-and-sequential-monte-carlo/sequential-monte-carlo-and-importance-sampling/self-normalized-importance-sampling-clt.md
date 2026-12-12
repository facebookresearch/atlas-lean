# Geweke's central limit theorem for self-normalized importance sampling

Self-normalized importance sampling is asymptotically normal with an explicit variance when the weighted second moment is finite, and its asymptotic variance can be estimated consistently from the same sample.

**Theorem (Geweke).** Let $p$ be an unnormalized target density with $c=\int p\in(0,\infty)$ and $\pi=p/c$, let $I$ be a probability density with $I>0$ wherever $p>0$, and let $\theta_1,\theta_2,\dots$ be i.i.d. from $I$ with weights $w(\theta)=p(\theta)/I(\theta)$. For $g$ with $E_\pi|g|<\infty$ let

$$
\bar g_n=\frac{\sum_{i\le n}w(\theta_i)g(\theta_i)}{\sum_{i\le n}w(\theta_i)}\quad\text{when }\textstyle\sum_{i\le n}w(\theta_i)>0,\qquad\bar g_n=0\ \text{otherwise}.
$$

If $E_\pi[g^2w]<\infty$ and $E_\pi[w]<\infty$, then

$$
\sqrt n\bigl(\bar g_n-E_\pi g\bigr)\Longrightarrow N(0,\sigma^2),\qquad\sigma^2=E_I\Bigl[\bigl(g-E_\pi g\bigr)^2\frac{\pi^2}{I^2}\Bigr],
$$

and $\hat\sigma^2_n=n\sum_iw(\theta_i)^2(g(\theta_i)-\bar g_n)^2/(\sum_iw(\theta_i))^2$ (with the same convention) converges almost surely to $\sigma^2$.

Almost sure convergence of $\bar g_n$ to $E_\pi g$ under $E_\pi|g|<\infty$ alone is the self-normalized consistency theorem already in the graph, which uses the same zero convention; here it is used, not restated. Eventually $\sum_iw(\theta_i)>0$ almost surely, so the convention affects only finitely many $n$.

## Expansion

Apply the strong law separately to the numerator and denominator, whose means are $c\,E_\pi g$ and $c$, to get almost-sure convergence of the ratio. Apply the bivariate central limit theorem to $(wg,w)$ under $I$ and the delta method for the ratio, simplifying the variance to the stated form. Prove consistency of $\hat\sigma^2_n$ by the strong law for $w^2(g-E_\pi g)^2$ together with $\bar g_n\to E_\pi g$.

## Depends on

- [Consistency of self-normalized importance sampling and the range of the effective sample size](../../monte-carlo-and-importance-sampling/self-normalized-importance-sampling-ratio-consis.md)

## Proof depends on

- [Consistency of self-normalized importance sampling and the range of the effective sample size](../../monte-carlo-and-importance-sampling/self-normalized-importance-sampling-ratio-consis.md)
- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- J. Geweke, *Bayesian inference in econometric models using Monte Carlo integration*, Econometrica 57(6) (1989), 1317–1339, <https://doi.org/10.2307/1913710>.
