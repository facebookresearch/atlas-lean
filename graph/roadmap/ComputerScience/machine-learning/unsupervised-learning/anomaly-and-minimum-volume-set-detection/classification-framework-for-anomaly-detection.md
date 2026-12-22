# A classification framework for anomaly detection

Density level detection can be cast as binary classification between the data distribution and a reference measure; when the level set's boundary has reference measure zero, consistent classifiers, in particular kernel SVMs, give consistent anomaly detectors.

**Theorem (Steinwart–Hush–Scovel).** Let $\mu$ and $Q$ be probability measures on $X$ with $Q$ having density $h$ with respect to $\mu$, fix $\rho>0$, and define the level-detection performance of a measurable $f:X\to\mathbb R$ by $S_{\mu,h,\rho}(f)=\mu(\{f>0\}\triangle\{h>\rho\})$. Let $s=\frac{1}{1+\rho}$ and $P=Q\ominus_s\mu$ be the distribution on $X\times\{-1,1\}$ with $P(A)=s\,\mathbb E_{x\sim Q}\mathbf 1_A(x,1)+(1-s)\,\mathbb E_{x\sim\mu}\mathbf 1_A(x,-1)$, with classification risk $R_P(f)=P(\operatorname{sign}f(x)\ne y)$ where $\operatorname{sign}t=1$ iff $t>0$, and Bayes risk $R_P^*$.

1. $P(y=1\mid x)=\frac{s\,h(x)}{s\,h(x)+1-s}$ for $P_X$-a.e. $x$, and $\{P(y=1\mid x)>1/2\}$ coincides $\mu$-a.s. with $\{h>\rho\}$; the Bayes rule $\operatorname{sign}(2P(y=1\mid x)-1)$ assigns the tie set $\{h=\rho\}$ to $-1$.
2. If $\mu(\{h=\rho\})=0$, then for every sequence of measurable $f_n$, $S_{\mu,h,\rho}(f_n)\to0$ if and only if $R_P(f_n)\to R_P^*$. Without this condition the equivalence fails (for $Q=\mu$, $\rho=1$, every $f$ is Bayes-optimal while $f\equiv1$ has $S=1$). Under a Tsybakov-type condition on $h$ near $\rho$, the source gives a quantitative comparison inequality.
3. If $X$ is a compact metric space, $k$ a universal kernel and $\mu(\{h=\rho\})=0$, the source's SVM trained on $n$ samples from $Q$ and $n$ samples from $\mu$, with $\lambda_n\to0$ and $n\lambda_n^2\to\infty$ (or the variants in the source), satisfies $S_{\mu,h,\rho}(f_n)\to0$ in probability: it is universally consistent for density level detection.

## Expansion

Compute the posterior of the constructed problem directly from the definition of $P$ and verify $\eta>1/2\iff h>\rho$. For the equivalence, write the excess classification risk as $\int|2\eta-1|\,\mathbf 1\{\text{disagreement}\}\,dP_X$ and note that $|2\eta-1|>0$ off the tie set; since $\mu$ and $P_X$ have the same null sets, convergence of the excess risk is equivalent to $\mu$-measure convergence of the symmetric difference exactly when the tie set is $\mu$-null. Part 3 is the source's Theorem 12: universal consistency of the SVM for the two-sample classification problem, proved by a Hoeffding-type concentration for the combined risk over $Q\otimes\mu$ followed by Steinwart's universal consistency argument for SVMs with universal kernels; Corollary 13 transfers it through part 2.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Sources

- I. Steinwart, D. Hush and C. Scovel, *A classification framework for anomaly detection*, Journal of Machine Learning Research 6 (2005), Proposition 2, Corollary 3, Theorems 4, 10 and 12, Corollary 13. [https://jmlr.org/papers/v6/steinwart05a.html](https://jmlr.org/papers/v6/steinwart05a.html)
