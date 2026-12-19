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

- [Expected two-to-one norm of a random matrix](tournament-bounds/expected-two-to-one-norm.md)
- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)

## Expansion

A complete expansion develops three steps from Cherapanamjeri, Flammarion, and Bartlett (2019):

1. **Deterministic centrality event on block means.** Isolate the high-probability centrality condition on the $k$ block means $Z_1, \dots, Z_k$ around $\mu$.
2. **Distance and direction estimation via interior-point SDP.** Show that solving two polynomial-size semidefinite programs (Algorithms 4 and 5, reducible to dimension $k$ via the span of the $k$ block means) estimates both $\|x_t - \mu\|_2$ up to a constant factor and a unit descent direction $g_t$ with $\langle g_t, \mu - x_t \rangle \ge c \|x_t - \mu\|_2$ whenever $\|x_t - \mu\|_2$ exceeds the sub-Gaussian radius.
3. **Geometric contraction.** Prove linear decay of $\|x_t - \mu\|_2$ at step size $\gamma = 1/20$, terminating in $O(\log(\|\mu\|_2 / \varepsilon))$ iterations (or $O(\log d)$ from the median-of-means estimate).

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, *Fast mean estimation with sub-Gaussian rates*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Theorem 1 and Section 4.2. <https://proceedings.mlr.press/v99/cherapanamjeri19b.html>
- Y. Cherapanamjeri, N. Flammarion and P. L. Bartlett, [*Fast mean estimation with sub-Gaussian rates*](https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf), COLT 2019, PMLR 99, Appendix B, Definition 14 and Lemmas 17 and 18, PDF pp. 14–16, in the proof of Lemma 11, and Appendix G, PDF p. 21, where Lemma 11 enters the proof of Theorem 1, for the two-to-one norm estimate.
