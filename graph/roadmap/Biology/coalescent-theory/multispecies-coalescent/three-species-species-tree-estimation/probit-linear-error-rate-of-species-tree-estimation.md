# Probit-linear error rate of species-tree estimation

When the vector of mean per-locus scores of the true tree and two alternatives is exactly Gaussian, the probability of choosing a wrong tree lies between two explicit multiples of a normal tail. Its probit therefore decreases asymptotically linearly in $\sqrt m$, where $m$ is the number of loci.

**Setting.** Many species-tree estimators for three species pick the tree whose per-locus score has the largest sample mean. Index the true tree by $1$ and the two alternatives by $2, 3$. Let $\mu_1 > \mu_2$ and $\Delta\mu = \mu_1 - \mu_2$, and let $\Sigma = (\sigma_{jk})$ be a positive semidefinite $3 \times 3$ matrix with equal alternative variances, $\sigma_{22} = \sigma_{33}$, and equal covariances with the true tree, $\sigma_{12} = \sigma_{13}$. For each number of loci $m \ge 1$, take the vector $\bar z = (\bar z_1, \bar z_2, \bar z_3)^{\mathsf T}$ of mean scores to be exactly Gaussian, $\bar z \sim \mathcal N_3(\mu, \Sigma/m)$ with $\mu = (\mu_1, \mu_2, \mu_2)^{\mathsf T}$, and let

$$\zeta(m) = \Pr\{\bar z_1 < \max(\bar z_2, \bar z_3)\}$$

be the error probability. Write $\Phi$ for the standard normal distribution function and $\Phi^{-1}$ for its inverse. Let

$$v = \sigma_{11} - 2\sigma_{12} + \sigma_{22}, \qquad s_2^2 = \tfrac12(\sigma_{22} - \sigma_{23}), \qquad s_1^2 = v - s_2^2,$$

assume $s_1^2 > 0$, take $s_1, s_2 \ge 0$, and put $a = s_2/s_1$ and $h = h(m) = \Delta\mu\sqrt m/\sqrt v$.

**Theorem.**

1. (Bounds.) For every $m \ge 1$, $h = (\Delta\mu\sqrt m/s_1)/\sqrt{1 + a^2}$ and

    $$\Phi(-h)\Big(1 + \tfrac{2}{\pi}\tan^{-1} a\Big) \le \zeta(m) < 2\Phi(-h);$$

    in particular $-h \le \Phi^{-1}(\zeta(m))$.
2. (Upper bound on the probit.) There is a function $r(t) = o(1/t)$ as $t \to \infty$ with $2\Phi(-t) = \Phi\big(-t + \tfrac{\log 2}{t} + r(t)\big)$ for all large $t$, and $\Phi^{-1}(\zeta(m)) < -h + \tfrac{\log 2}{h} + r(h)$ for all large $m$.
3. (Probit-linear decline.) As $m \to \infty$,

    $$\frac{\Phi^{-1}(\zeta(m))}{\sqrt m} \to -\frac{\Delta\mu}{\sqrt{\sigma_{11} - 2\sigma_{12} + \sigma_{22}}}.$$

These conclusions are about the exact Gaussian law of $\bar z$, not about finite samples of i.i.d. scores, for which $\bar z$ is only approximately Gaussian for large $m$.

## Remarks

The source's claims beyond the statement above. For i.i.d. per-locus scores with these means and variances, Zhu and Yang's Theorem 1(a) gives the approximation "(6)

$$\zeta \approx \Phi\!\left(\frac{-\Delta\mu\sqrt m + \sqrt{\tfrac{1}{\pi}(\sigma_2^2 - \sigma_{23})}}{\sqrt{\sigma_1^2 - 2\sigma_{12} + \sigma_2^2 - \tfrac1\pi(\sigma_2^2 - \sigma_{23})}}\right) \equiv \zeta_N(m, \Delta\mu, \sigma_1^2, \sigma_2^2, \sigma_{12}, \sigma_{23}),$$

where $\Phi$ is the cumulative distribution function (CDF) for the normal distribution $N(0, 1)$", with $\sigma_1^2 = \sigma_{11}$ and $\sigma_2^2 = \sigma_{22}$, and they add: "For practical calculations for finite $m$ in this paper, equation (6) is more accurate (see Appendix A) and will be used later." The statement above does not use this approximation. For the bounds of item 1, the source states (Appendix A, after (A15)): "Note that the bounds apply to all $a > 0$ and $b > 0$." Item 1 also covers $a = 0$, which goes beyond the source. For item 3, the source states after Theorem 1 that "the bounds $\Phi(-h) \le \zeta < 2\Phi(-h)$ suggest that when $m \to \infty$, the probit transform of the species-tree error probability, $\Phi^{-1}(\zeta)$, where $\Phi^{-1}$ is the inverse CDF of $\mathbb N(0, 1)$, decreases linearly with $\sqrt m$." The limit in item 3 goes beyond what the source proves.

## Expansion

Approximate $\max(\bar z_2, \bar z_3)$ by a normal variable with Clark's moments for the maximum of two exchangeable correlated normals: its mean exceeds $\mu_2$ by $\sqrt{(\sigma_2^2 - \sigma_{23})/(\pi m)}$ and its variance and covariance with $\bar z_1$ follow from the same formulas. Then $\bar z_1 - \max(\bar z_2, \bar z_3)$ is approximately normal and $\zeta$ is its probability of being negative; this heuristic gives the approximation (6) in the Remarks only. The bounds of item 1 are proved separately in the source's Appendix A, where tighter bounds are also derived; the lower bound gives $\Phi^{-1}(\zeta) \ge -h$, and the upper bound $2\Phi(-h)$, rewritten with the normal tail asymptotics, gives $\Phi^{-1}(\zeta) < -h + O(1/h)$.

## Sources

- T. Zhu and Z. Yang, "Complexity of the simplest species tree problem", *Molecular Biology and Evolution* (2021), Theorem 1 (Eqs. 6–7), the remark following it, Corollary 2 (Eq. 8) and Appendix A. <https://doi.org/10.1093/molbev/msab009> (PMC8382899)
