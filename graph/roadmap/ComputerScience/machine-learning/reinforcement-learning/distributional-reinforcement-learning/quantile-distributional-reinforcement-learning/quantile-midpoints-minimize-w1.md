# Quantile midpoints minimize the 1-Wasserstein error on an interval

Let $F$ be the
cumulative distribution function of a probability distribution on $\mathbb{R}$ with bounded first
moment, let $F^{-1}$ be its inverse, the quantile function, and let $\tau, \tau' \in [0, 1]$ with
$\tau < \tau'$. Then $F^{-1}((\tau + \tau')/2)$ is a minimizer over $\theta \in \mathbb{R}$ of
$\int_\tau^{\tau'} \bigl\lvert F^{-1}(\omega) - \theta \bigr\rvert \, d\omega$, and if $F^{-1}$ is
continuous at $(\tau + \tau')/2$, then $F^{-1}((\tau + \tau')/2)$ is the unique minimizer. If $F$
is continuous, the set of $\theta \in \mathbb{R}$ minimizing this integral is
$\{\theta \in \mathbb{R} : F(\theta) = (\tau + \tau')/2\}$.

## Remarks

The source's claims beyond the statement above. Dabney, Rowland, Bellemare and Munos, in their Lemma 2 (p. 2895, restated in the appendix, p. 2900). The source's proof applies only to a continuous $F$: it takes the subgradient of the integral in $\theta$ to be single-valued (p. 2900).

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: Lemma 2 (p. 2895) and its proof (p. 2900); also arXiv:1710.10044v1.
