# SCAD-penalized logistic model for SNP-SNP interactions

Let $n$ and $m$ be natural numbers (either may be $0$). Subjects are indexed by $i \in \{0, \dots, n-1\}$ and SNPs by $j \in \{0, \dots, m-1\}$. Let $X_{ij}$ be real genotype codes, let $y_i \in \{0, 1\}$ be the observed disease statuses ($1$ for a case), and let $\lambda > 0$ and $a > 2$ be real numbers.

The coefficients are indexed by the $m$ main effects $j$ and the pairs $(j, k)$ of SNPs with $j < k$; a coefficient vector $\theta$ has main-effect coordinates $\theta_j$ and interaction coordinates $\theta_{jk}$. For an intercept $b \in \mathbb{R}$ and a coefficient vector $\theta$, the linear predictor and the disease probability of subject $i$ are

$$
\eta_i = b + \sum_{j} \theta_j X_{ij} + \sum_{j<k} \theta_{jk} X_{ij} X_{ik}, \qquad \pi_i = \frac{1}{1 + e^{-\eta_i}}.
$$

The disease law is the product over subjects of the Bernoulli laws on $\{0, 1\}$ that give $1$ probability $\pi_i$. The likelihood $L(b, \theta)$ of the observed statuses is the product of $\pi_i$ over the subjects with $y_i = 1$ and of $1 - \pi_i$ over those with $y_i = 0$, and the deviance is $D(b, \theta) = 2 \sum_i \big(\log(1 + e^{\eta_i}) - y_i \eta_i\big)$. For a function $P : \mathbb{R} \to \mathbb{R}$, the penalized deviance is $D_P(b, \theta) = D(b, \theta) + \sum_c P(|\theta_c|)$, where $c$ runs over all main-effect and interaction indices (the intercept is not penalized). The design matrix $Z$ has as row $i$ the values $X_{ij}$ followed by the products $X_{ij} X_{ik}$ for $j < k$. With $y = (y_i)$ as a real vector, $\operatorname{RSS}(\theta) = \sum_i (y_i - (Z\theta)_i)^2$, and the [lasso objective](../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/lasso.md) is $\operatorname{RSS}(\theta) + \lambda \sum_c |\theta_c|$.

The SCAD slope and the SCAD penalty are, for every real $t$,

$$
s(t) = \lambda \Big( \mathbf 1(t \le \lambda) + \frac{\max(a\lambda - t, 0)}{(a-1)\lambda} \, \mathbf 1(t > \lambda) \Big), \qquad p(t) = \int_0^t s(u)\, du,
$$

with the oriented integral when $t < 0$. For $z \in \mathbb{R}$ let $Q_z(t) = (z - t)^2/2 + p(|t|)$, and let $S_\lambda(z)$ be the soft thresholding of $z$ at $\lambda$: $z - \lambda$ if $z > \lambda$, $z + \lambda$ if $z < -\lambda$, and $0$ otherwise. For $b$, $\theta$ and a coefficient index $j$, write $\theta^{(j \to t)}$ for $\theta$ with its $j$-th coordinate replaced by $t$, and $D_j'(t)$ for the derivative of $u \mapsto D(b, \theta^{(j \to u)})$ at $u = t$ (taken to be $0$ where that derivative does not exist).

Then:

1. There are $m + m(m-1)/2$ coefficients.
2. For all $b$, $\theta$ and $i$: $\log\big(\pi_i / (1 - \pi_i)\big) = \eta_i$.
3. For all $b$, $\theta$ and $i$: under the disease law, the status of subject $i$ is Bernoulli, equal to $1$ with probability $\pi_i$.
4. For all $b$ and $\theta$: the disease law gives the observed status vector $y$ probability $L(b, \theta)$, and $D(b, \theta) = -2 \log L(b, \theta)$.
5. For all $b$ and $\theta$, with $P(t) = \lambda t$: $D_P(b, \theta) = -2 \log L(b, \theta) + \big(\operatorname{RSS}(\theta) + \lambda \sum_c |\theta_c|\big) - \operatorname{RSS}(\theta)$.
6. For all $b$ and $\theta$: $D_p(b, \theta) = -2 \log L(b, \theta) + \sum_c p(|\theta_c|)$, and $\theta$ minimizes $D_p(b, \cdot)$ over all coefficient vectors if and only if $-2 \log L(b, \theta) + \sum_c p(|\theta_c|) \le -2 \log L(b, \theta') + \sum_c p(|\theta'_c|)$ for every coefficient vector $\theta'$.
7. $p(0) = 0$, and $t \mapsto p(|t|)$ is not differentiable at $0$.
8. For every $t > 0$, $p$ is differentiable at $t$ with derivative $s(t)$.
9. If $0 \le t \le \lambda$, then $p(t) = \lambda t$ and $s(t) = \lambda$. If $\lambda < t \le a\lambda$, then $s(t) = (a\lambda - t)/(a - 1)$. If $t \ge a\lambda$, then $s(t) = 0$ and $p(t) = (a+1)\lambda^2/2$.
10. For every $z$, $Q_z$ has exactly one global minimizer.
11. For every $z$ and every global minimizer $t$ of $Q_z$: if $|z| \le \lambda$, then $t = 0$; if $|z| \ge a\lambda$, then $t = z$ and $S_\lambda(z) \ne z$.
12. For every $b$, every local minimizer $\theta$ of $D_p(b, \cdot)$ and every coefficient index $j$: if $|\theta_j| > a\lambda$, then $t \mapsto p(|t|)$ has derivative $0$ at $\theta_j$ and $D_j'(\theta_j) = 0$; if $|\theta_j| < \lambda$ and $|D_j'(\theta_j)| < \lambda$, then $\theta_j = 0$.
13. For all $b$, $\theta$ and every coefficient index $j$ with $|D_j'(0)| < \lambda$, there is $\varepsilon > 0$ such that $D_p(b, \theta^{(j \to 0)}) < D_p(b, \theta^{(j \to t)})$ whenever $0 < |t| < \varepsilon$.

## Sources

- Gou J, Zhao Y, Wei Y, Wu C, Zhang R, Qiu Y, Zeng P, Tan W, Yu D, Wu T, Hu Z, Lin D, Shen H, Chen F. Stability SCAD: a powerful approach to detect interactions in large-scale genomic study. *BMC Bioinformatics* 15:62 (2014). <https://doi.org/10.1186/1471-2105-15-62> (PMCID: PMC3984751). Eqs. (1)-(2) and the penalty definitions in Methods.
- J. Fan and R. Li, "Variable selection via nonconcave penalized likelihood and its oracle properties", *Journal of the American Statistical Association* 96 (2001), 1348–1360, Theorem 2. <https://doi.org/10.1198/016214501753382273>
