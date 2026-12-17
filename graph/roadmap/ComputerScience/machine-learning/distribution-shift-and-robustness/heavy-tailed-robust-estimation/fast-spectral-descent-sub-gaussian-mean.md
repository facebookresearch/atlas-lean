# SDP-guided descent for sub-Gaussian multivariate mean estimation

The iterative SDP-guided descent algorithm of Cherapanamjeri, Flammarion, and Bartlett achieves the optimal Lugosi–Mendelson sub-Gaussian rate under finite second moments in time $\tilde{O}(n d + k^2 d + k^{3.5})$, dramatically accelerating Hopkins' degree-8 sum-of-squares estimator.

Let $d \ge 1$ and $n \ge 1$ be integers, let $X_1, \dots, X_n \in \mathbb{R}^d$ be i.i.d. random vectors with mean $\mu$ and finite covariance matrix $\Sigma$, let $\delta \in (0, 1)$, and let $\varepsilon > 0$ be a target numerical accuracy parameter. Partition the sample into $k = 3200 \log(1/\delta)$ disjoint blocks (Algorithm 1, step 2; assuming $k \le n$). Running the Cherapanamjeri–Flammarion–Bartlett descent algorithm with step size $\gamma = 1/20$ for $T = 1000 \log(\|\mu\|_2 / \varepsilon)$ iterations (or $T = 1000 \log d$ iterations when initialized with the median-of-means estimate), solving a $k$-dimensional SDP by interior-point methods at each step, returns a vector $x^*$ in total time $\tilde{O}(n d + k^2 d + k^{3.5})$ satisfying, with probability at least $1 - \delta$,

$$
\|x^* - \mu\|_2 \le \max\left(\varepsilon,\; 480000 \left(\sqrt{\frac{\operatorname{Tr}(\Sigma)}{n}} + \sqrt{\frac{\|\Sigma\|_{\mathrm{op}} \log(1/\delta)}{n}}\right)\right).
$$

## Depends on

- [Lugosi–Mendelson median-of-means tournament estimator](median-of-means-tournament-estimator.md)
- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Proof depends on


- [Sub-Gaussian optimality of the Lugosi–Mendelson median-of-means tournament](lugosi-mendelson-tournament-sub-gaussian-bound.md)
- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [SDP distance estimation away from the mean](sdp-distance-away-from-mean.md)
- [Alignment of the signed spectral SDP direction](sdp-spectral-direction-alignment.md)
- [One-step contraction at step size 1/20](sdp-descent-one-step-contraction.md)

## Expansion

1. **High-probability centrality of the block means.** Establish Assumption 2 for the $k$ equal-sized block means: with probability at least $1-\delta$, the centrality SDP centered at $\mu$ has optimum at most $k/20$ at every threshold $r\ge 300(\sqrt{\operatorname{Tr}(\Sigma)/n}+\sqrt{k\|\Sigma\|_{\mathrm{op}}/n})$. This requires the concentration argument in Lemma 11 and Appendix B; the selector overlap result assumes centrality rather than proving its probability.

2. **Interior-point implementation of distance and direction estimation.** The far-point guarantees for Algorithms 4 and 5 are stated for exact SDP solutions. Account for the reduction to the span of the $k$ block means, the monotone threshold search in Algorithm 4, and the solve accuracy and interior-point costs needed for the runtime in Section 4.2.

3. **Stopping and return guarantee.** The one-step contraction controls iterates outside the central ball. Iterate it to obtain the $O(\log(\|\mu\|_2/\varepsilon))$ bound from zero, and justify the $O(\log d)$ bound from the median-of-means initialization. If an iterate enters the central ball, establish the near-mean score bound of Lemma 8 and use the minimum-score return rule to control the error of the selected iterate, which need not itself lie in the ball.

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, *Fast mean estimation with sub-Gaussian rates*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Theorem 1 and Section 4.2. <https://proceedings.mlr.press/v99/cherapanamjeri19b.html>
