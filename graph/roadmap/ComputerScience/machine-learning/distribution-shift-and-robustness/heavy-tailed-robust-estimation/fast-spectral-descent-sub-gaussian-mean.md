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
- [SDP distance estimation away from the mean](sdp-distance-away-from-mean.md)
- [Alignment of the signed spectral SDP direction](sdp-spectral-direction-alignment.md)
- [One-step contraction at step size 1/20](sdp-descent-one-step-contraction.md)

## Expansion

1. **High-probability centrality of the block means.** Establish Assumption 2 for the $k$ equal-sized block means: with probability at least $1-\delta$, the centrality SDP centered at $\mu$ has optimum at most $k/20$ at every threshold $r\ge 300(\sqrt{\operatorname{Tr}(\Sigma)/n}+\sqrt{k\|\Sigma\|_{\mathrm{op}}/n})$. This requires the concentration argument in Lemma 11 and Appendix B; the selector overlap result assumes centrality rather than proving its probability.

2. **Interior-point implementation of distance and direction estimation.** The far-point guarantees for Algorithms 4 and 5 are stated for exact SDP solutions. Account for the reduction to the span of the $k$ block means, the monotone threshold search in Algorithm 4, and the solve accuracy and interior-point costs needed for the runtime in Section 4.2.

3. **Stopping and return guarantee.** The one-step contraction controls iterates outside the central ball. Iterate it to obtain the $O(\log(\|\mu\|_2/\varepsilon))$ bound from zero, and justify the $O(\log d)$ bound from the median-of-means initialization. If an iterate enters the central ball, establish the near-mean score bound of Lemma 8 and use the minimum-score return rule to control the error of the selected iterate, which need not itself lie in the ball.

- Define the block means $Z_1, \dots, Z_k$ as the means of the $k = 3200 \log(1/\delta)$ consecutive bins of $n/k$ sample points, and Algorithm 1 as the iteration $x_{t+1} = x_t + \gamma d_t g_t$ from $x_0 = 0$, with $d_t$ and $g_t$ the outputs of the distance and gradient estimation steps at $x_t$, returning the iterate with the smallest $d_t$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Algorithm 1, p. 5).
- Define the relaxation $MT(x, r, Z)$ as the semidefinite program over a positive semidefinite matrix $X$ indexed by $1, b_1, \dots, b_k, v_1, \dots, v_d$ that maximizes $\sum_i X_{1, b_i}$ subject to $X_{1, b_i} = X_{b_i, b_i}$, $X_{1,1} = 1$, $\sum_j X_{v_j, v_j} = 1$ and $\langle v_{b_i}, Z_i - x \rangle \ge X_{b_i, b_i} r$ for each $i$, where $v_{b_i} = (X_{b_i, v_1}, \dots, X_{b_i, v_d})$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, §4.1, p. 9).
- Define Algorithm 4 as returning $d^* = \max\{r > 0 : MT(x, r, Z) \ge 0.9k\}$, and Algorithm 5 as taking the top singular vector $g$ of the $v$-block of an optimal solution of $MT(x, d^*, Z)$ and returning $g$ if $\langle Z_i - x, g \rangle \ge 0$ for at least $0.9k$ indices and $-g$ otherwise (Cherapanamjeri, Flammarion, and Bartlett, 2019, Algorithms 4 and 5, p. 9).
- Define Assumption 2 as the condition that for every $r \ge 300 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ every feasible solution $X$ of $MT(\mu, r, Z)$ has $\sum_i X_{b_i, b_i} \le k/20$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, §4.3, Assumption 2, p. 10).
- Prove that if $Y_1, \dots, Y_k$ are i.i.d. with mean $\mu$ and covariance $\Lambda$, $k \ge 3200 \log(1/\delta)$ and $r \ge 300 (\sqrt{\operatorname{Tr} \Lambda / k} + \sqrt{\|\Lambda\|})$, then with probability at least $1 - \delta$ every feasible solution $X$ of the relaxation $MT(\mu, r, Y)$ has $\sum_i X_{b_i, b_i} \le k/20$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Lemma 11, p. 12, and its proof in Appendix B, pp. 14–18).
- Prove that under Assumption 2 a positive semidefinite $X$ with $X_{1,1} = 1$, $X_{b_i, b_i} = X_{1, b_i}$, $\sum_j X_{v_j, v_j} = 1$ and $\sum_i X_{b_i, b_i} \ge 0.9k$ has at least $0.85k$ indices $i$ with $\langle Z_i - \mu, v_{b_i} \rangle < X_{b_i, b_i} \cdot 300 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ and at least $k/3$ indices $j$ with $X_{b_j, b_j} \ge 0.85$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Lemma 7, p. 11, and its proof in Appendix C, p. 18).
- Prove that under Assumption 2, if $\|x - \mu\| \le 6000 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ then Algorithm 4 returns $d' \le 7500 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Lemma 8, p. 11, and its proof in Appendix D, pp. 18–19).
- Prove that under Assumption 2, if $\tilde d = \|x - \mu\| \ge 6000 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ then Algorithm 4 returns $d'$ with $0.95 \tilde d \le d' \le 1.25 \tilde d$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Lemma 9, p. 11, and its proof in Appendix E, p. 19).
- Prove that under Assumption 2, if $\|x - \mu\| \ge 6000 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ and $\Delta$ is the unit vector along $\mu - x$, then Algorithm 5 returns $g$ with $\langle g, \Delta \rangle \ge 1/15$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Lemma 10, p. 11, and its proof in Appendix F, pp. 19–20).
- Prove that under Assumption 2, if no iterate lies within distance $6000 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ of $\mu$, then with step size $\gamma = 1/20$, $\|x_{t+1} - \mu\|^2 \le (1 - 1/500) \|x_t - \mu\|^2$ at every step (Cherapanamjeri, Flammarion, and Bartlett, 2019, Appendix G, Case 1, p. 21).
- Prove that under Assumption 2, if some iterate lies within distance $6000 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ of $\mu$, then the output satisfies $\|x^* - \mu\| \le 8000 (\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{k \|\Sigma\| / n})$ (Cherapanamjeri, Flammarion, and Bartlett, 2019, Appendix G, Case 2, p. 21).
- Prove that interior-point methods solve a semidefinite program with $O(k^2)$ variables and $O(k)$ constraints in time $O(k^{3.5})$ (used without proof in Cherapanamjeri, Flammarion, and Bartlett, 2019, §4.2, p. 10, citing Alizadeh, 1995).

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, *Fast mean estimation with sub-Gaussian rates*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Theorem 1 and Section 4.2. <https://proceedings.mlr.press/v99/cherapanamjeri19b.html>
- Y. Cherapanamjeri, N. Flammarion and P. L. Bartlett, [*Fast mean estimation with sub-Gaussian rates*](https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf), COLT 2019, PMLR 99, Appendix B, Definition 14 and Lemmas 17 and 18, PDF pp. 14–16, in the proof of Lemma 11, and Appendix G, PDF p. 21, where Lemma 11 enters the proof of Theorem 1, for the two-to-one norm estimate.
