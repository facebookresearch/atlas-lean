# Q-aggregation estimator and sharp oracle inequality

The $Q$-aggregation estimator minimizes a convex combination of the empirical risk of a mixture $f_\theta$ and the weighted average of individual empirical risks plus a linear prior-complexity penalty, achieving sharp minimax-optimal oracle inequalities both in expectation and with high probability for model-selection aggregation.

Let $n \ge 1$, let $\mathcal{D} = \{f_1, \dots, f_M\}$ ($M \ge 2$) be a dictionary of bounded measurable predictors with $|f_j(x)| \le b$, let $(X_1, Y_1), \dots, (X_n, Y_n) \stackrel{\text{i.i.d.}}{\sim} P$ with squared loss $\hat{R}_n(f) = \frac{1}{n} \sum_{i=1}^n (f(X_i) - Y_i)^2$, let $\pi = (\pi_1, \dots, \pi_M) \in \Delta_M$ be a strictly positive prior distribution on $\{1, \dots, M\}$, and let $\nu \in (0, 1)$ (canonically $\nu = 1/2$) and $\beta > 0$. Define the **$Q$-aggregation estimator** $\hat{f}^Q = f_{\hat{\theta}^Q}$ by minimizing over the probability simplex $\Delta_M$ the convex functional

$$
\hat{\theta}^Q \in \arg\min_{\theta \in \Delta_M} \left\{(1 - \nu) \hat{R}_n(f_\theta) + \nu \sum_{j=1}^M \theta_j \hat{R}_n(f_j) + \frac{\beta}{n} \sum_{j=1}^M \theta_j \log\left(\frac{1}{\pi_j}\right)\right\}.
$$

Assume $|Y| \le b$ and $\max_{1 \le j \le M} |f_j(X)| \le b$ almost surely, let the squared loss satisfy Lecué–Rigollet Assumption 1 on $[-b, b]$ with Lipschitz constant $C_b$ and modulus of strong convexity $C_\ell$, set $\mu = \min(\nu, 1 - \nu) C_\ell / 10$, and let $\beta$ satisfy Equation (1.4):

$$
\beta > \max\left(\frac{8 C_b^2 (1 - \nu)^2}{\mu},\; 4 \sqrt{3} \, b C_b (1 - \nu),\; \frac{C_b \nu (\nu C_b + 4 \mu b)}{\mu}\right).
$$

Write $R(f) = \mathbb{E}[(f(X) - Y)^2]$. Then (Lecué–Rigollet Theorem A) for every $x > 0$, with probability at least $1 - e^{-x}$,

$$
R(\hat{f}^Q) \le \min_{1 \le j \le M} \left\{R(f_j) + \frac{\beta}{n} \log\left(\frac{1}{\pi_j}\right)\right\} + \frac{2 \beta x}{n},
$$

and in expectation $\mathbb{E}[R(\hat{f}^Q)] \le \min_{1 \le j \le M} \bigl\{R(f_j) + \frac{\beta}{n} \log(1 / \pi_j)\bigr\}$.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Suboptimality of selectors for model-selection aggregation](erm-suboptimality-for-model-selection-aggregation.md)

## Proof depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Oracle inequalities for the Gibbs posterior](../../pac-bayes-bounds/pac-bayes-kl-and-catoni-bounds/gibbs-posterior-oracle-inequality.md)
- [Bernstein's inequality](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/bernstein-inequality.md)
- [Exponential moment of a Rademacher sum](../../rademacher-complexity/average-exp-sign-corr-le.md)
- [Standard simplex](../../../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/simplex.md)
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Expansion

A complete expansion structures the proof of Dai–Rigollet–Zhang (2012) and Lecué–Rigollet (2014) in three steps:

1. **Exact variance-bonus identity.** Rewrite the $Q$-functional as $\hat{R}_n(f_\theta) + \nu \sum_{j=1}^M \theta_j \|f_j - f_\theta\|_n^2 + \frac{\beta}{n} \sum_{j=1}^M \theta_j \log(1/\pi_j)$, showing that the interpolation injects an explicit empirical variance bonus $\nu \sum_j \theta_j \|f_j - f_\theta\|_n^2$.
2. **First-order optimality over the simplex.** Apply the KKT / variational inequality for $\hat{\theta}^Q$ against any comparator $e_k \in \Delta_M$ to bound $\hat{R}_n(f_{\hat{\theta}^Q}) - \hat{R}_n(f_k)$ in terms of the dispersion bonus and prior penalty.
3. **High-probability Bernstein control of cross terms.** Cancel the quadratic variance terms from Bernstein's inequality against the $\nu$-weighted dispersion bonus (yielding optimal high-probability deviation bounds in both fixed and random design).

- Define, for $\theta$ in the [standard simplex](../../../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/simplex.md) $\Delta_M$ and the squared loss $\ell(y,a)=(a-y)^2$, the losses $\ell_\theta(y,x)=\ell(y,f_\theta(x))$ and $\tilde\ell_\theta=(1-\nu)\ell_\theta+\nu\sum_{j=1}^M\theta_j\ell_{e_j}$, where $e_1,\dots,e_M$ is the canonical basis of $\mathbb R^M$, the risks $R(\theta)=\mathbb E\,\ell_\theta(Y,X)$ and $\tilde R(\theta)=\mathbb E\,\tilde\ell_\theta(Y,X)$, the quantities $V(\theta)=\sum_{j=1}^M\theta_j\|f_j-f_\theta\|_2^2$, with $\|\cdot\|_2$ the norm of [$L^2(P_X)$](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), and $K(\theta)=\sum_{j=1}^M\theta_j\log(1/\pi_j)$, and an oracle $\theta^*\in\arg\min_{\theta\in\Delta_M}\{\tilde R(\theta)+\mu V(\theta)+\frac\beta nK(\theta)\}$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, p. 8).
- Prove that if $Z_1,\dots,Z_n$ are independent and identically distributed real random variables with $|Z_1|\le c$ almost surely and $c_0>0$, then for every $0<\lambda<2c_0/(1+2c_0c)$ both $\mathbb E\exp\big(n\lambda\big(\frac1n\sum_{i=1}^nZ_i-\mathbb EZ_1-c_0\mathbb EZ_1^2\big)\big)\le1$ and $\mathbb E\exp\big(n\lambda\big(\mathbb EZ_1-\frac1n\sum_{i=1}^nZ_i-c_0\mathbb EZ_1^2\big)\big)\le1$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §2, Proposition 1, p. 6).
- Prove that for independent Rademacher variables $\varepsilon_1,\dots,\varepsilon_n$ and real numbers $a_1,\dots,a_n$, $\mathbb E\exp\big(\sum_{i=1}^n\varepsilon_ia_i\big)\le\exp\big(\frac12\sum_{i=1}^na_i^2\big)$ ([Exponential moment of a Rademacher sum](../../rademacher-complexity/average-exp-sign-corr-le.md)).
- Prove that if, almost surely, $|Y|\le b$, $|f_j(X)|\le b$ for every $j$, and $\ell(Y,\cdot)$ is strongly convex with modulus $C_\ell$ on $[-b,b]$, then $R(\theta)\le\sum_{j=1}^M\theta_jR(e_j)-\frac{C_\ell}2V(\theta)$ for every $\theta\in\Delta_M$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §2, Proposition 2, p. 7).
- Prove that if $\mu\le(1-\nu)C_\ell/2$, then $\theta\mapsto\tilde R(\theta)+\mu V(\theta)+\frac\beta nK(\theta)$ is convex on $\Delta_M$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, Proposition 3, p. 8).
- Prove that if $\mu\le(1-\nu)C_\ell/2$, then for every $\theta\in\Delta_M$, $\tilde R(\theta)-\tilde R(\theta^*)\ge\mu(V(\theta^*)-V(\theta))+\frac\beta n(K(\theta^*)-K(\theta))+\big(\frac{(1-\nu)C_\ell}2-\mu\big)\|f_\theta-f_{\theta^*}\|_2^2$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, Proposition 4, p. 9).
- Prove that if $10\mu\le\min(1-\nu,\nu)C_\ell$, $s>0$ and $\beta\ge2n/s$, then $R(\hat\theta^Q)\le\min_{1\le j\le M}\{R(e_j)+\frac\beta n\log(1/\pi_j)\}+2Z_n$, where $Z_n=(P-P_n)(\tilde\ell_{\hat\theta^Q}-\tilde\ell_{\theta^*})-\mu\sum_{j=1}^M\hat\theta^Q_j\|f_j-f_{\theta^*}\|_2^2-\mu\,(\hat\theta^Q)^{\top}H\theta^*-\frac1sK(\hat\theta^Q)$, the operators $P$ and $P_n$ act on functions of $(Y,X)$ with the sample $(Y_i,X_i)$, and $H$ is the $M\times M$ matrix with entries $H_{jk}=\|f_j-f_k\|_2^2$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, Proposition 5, pp. 9–11).
- Prove that if $\mathbb E\exp(nZ_n/\beta)\le1$, then $\mathbb P[Z_n>\beta x/n]\le e^{-x}$ for every $x>0$ and $\mathbb EZ_n\le0$ (stated without proof in Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, p. 11).
- Prove that $\mathbb E\exp\big(s\big[(1-\nu)(P-P_n)(\ell_{\hat\theta^Q}-\ell_{\theta^*})-\mu\sum_{j=1}^M\hat\theta^Q_j\|f_j-f_{\theta^*}\|_2^2-\frac1sK(\hat\theta^Q)\big]\big)\le1$ holds when $s\le\mu n/[2C_b(1-\nu)]^2$ and $s<n/(2\sqrt3\,bC_b(1-\nu))$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, inequalities (3.9)–(3.14), pp. 11–13).
- Prove that $\mathbb E\exp\big(s\big[\nu(P-P_n)\sum_{j=1}^M(\hat\theta^Q_j-\theta^*_j)\ell_{e_j}-\mu\,(\hat\theta^Q)^{\top}H\theta^*-\frac1sK(\hat\theta^Q)\big]\big)\le1$ holds when $s<2\mu n/(C_b\nu(\nu C_b+4\mu b))$ (Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, inequality (3.15), p. 13).
- Prove that $s=2n/\beta$, $\mu=\min(\nu,1-\nu)C_\ell/10$ and every $\beta$ satisfying Equation (1.4) meet the conditions on $\mu$, $s$ and $\beta$ in the preceding steps (stated without proof in Lecué and Rigollet, 2014, arXiv:1301.6080v3, §3, p. 13).

## Sources

- G. Lecué and P. Rigollet, *Optimal learning with Q-aggregation*, The Annals of Statistics 42(1) (2014), 211–224 (arXiv:1301.6080, Assumption 1, Equation (1.4), and Theorem A). <https://doi.org/10.1214/13-AOS1190>
- G. Lecué and P. Rigollet, arXiv:1301.6080v3 (IMS electronic reprint of Ann. Statist. 42 (2014), 211–224), read (SHA-256 23c1728b1eb1d93e489df45bd3dc3af73c8a66ed21f7e25f9bb654c393350bec).
