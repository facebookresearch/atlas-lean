# Ratio of the oracle diagonal and Bayes margins

**Lemma (Bickel–Levina, §2 Remark, equation (2.6)).** Consider two Gaussian classes $N_p(\mu_0,\Sigma)$ and $N_p(\mu_1,\Sigma)$ with equal priors, distinct means, and a common positive-definite covariance. Set $d=\mu_1-\mu_0$, $b=(\mu_0+\mu_1)/2$, $D=\operatorname{diag}(\Sigma)$, $R=D^{-1/2}\Sigma D^{-1/2}$, and $v=D^{-1/2}d$. The Bayes and oracle diagonal rules classify by the sign of $d^\top M^{-1}(x-b)$, using $M=\Sigma$ and $M=D$, respectively. Let $m_\Sigma$ and $m_D$ be the means of these scores under class 1 divided by their respective standard deviations. Then

$$
\frac{m_D}{m_\Sigma}=
\frac{v^\top v}{\sqrt{(v^\top Rv)(v^\top R^{-1}v)}}.
$$

The population margin for $M=\Sigma$ is $\sqrt{d^\top\Sigma^{-1}d}/2$. For $M=D$, it is $d^\top D^{-1}d/(2\sqrt{d^\top D^{-1}\Sigma D^{-1}d})$. Substituting $v=D^{-1/2}d$ in the ratio gives the identity.

## Depends on

- [Linear discriminant of a class](../gaussian-discriminant-analysis/discriminant.md)

## Sources

- P. J. Bickel and E. Levina, *Some theory for Fisher's linear discriminant function, 'naive Bayes', and some alternatives when there are many more variables than observations*, Bernoulli 10(6) (2004), §2, Remark following Theorem 1, p. 993, population error formulas and equation (2.6). <https://doi.org/10.3150/bj/1106314847>
