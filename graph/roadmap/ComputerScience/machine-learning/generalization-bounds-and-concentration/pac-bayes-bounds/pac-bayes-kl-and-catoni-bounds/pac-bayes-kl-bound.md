# Seeger's PAC-Bayes-kl bound for binary losses

For $q, p \in [0,1]$ let $\mathrm{kl}(q\,\|\,p) = q \ln\frac{q}{p} + (1-q)\ln\frac{1-q}{1-p}$ be the binary relative entropy in nats (a term with zero numerator contributes zero, and a term with positive numerator and zero denominator is $+\infty$). Let $\Theta$ be a measurable hypothesis space, $\ell : \Theta \times Z \to \{0,1\}$ a jointly measurable binary loss (such as the zero-one loss of a classifier), $P$ a prior probability measure on $\Theta$ fixed before the sample, $D$ a distribution on $Z$, $m \ge 1$ and $\delta \in (0,1)$. For each hypothesis $\theta$, write $L_S(\theta)=m^{-1}\sum_{j=1}^m\ell(\theta,S_j)$ and $L_D(\theta)=\int_Z\ell(\theta,z)\,dD(z)$. With probability at least $1 - \delta$ over $S \sim D^m$, every posterior probability measure $Q$ on $\Theta$ with $\mathrm{KL}(Q\,\|\,P) < \infty$, possibly depending on $S$, satisfies

$$
\mathrm{kl}\big(\mathbb{E}_Q L_S \,\big\|\, \mathbb{E}_Q L_D\big) \le \frac{\mathrm{KL}(Q\,\|\,P) + \ln((m+1)/\delta)}{m}.
$$

If $\Theta$ is countable with every subset measurable, taking point-mass posteriors gives: with probability at least $1 - \delta$ every $i$ with $P(\{i\}) > 0$ satisfies $\mathrm{kl}(L_S(i)\,\|\,L_D(i)) \le (\ln(1/P(\{i\})) + \ln((m+1)/\delta))/m$.

## Sources

- M. Seeger, "PAC-Bayesian Generalisation Error Bounds for Gaussian Process Classification", Journal of Machine Learning Research 3, 2002, Theorem 1.
