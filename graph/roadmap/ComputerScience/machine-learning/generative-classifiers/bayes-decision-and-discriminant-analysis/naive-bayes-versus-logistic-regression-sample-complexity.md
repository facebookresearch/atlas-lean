# Ng-Jordan: generative naive Bayes converges in logarithmically many samples

Naive Bayes reaches its asymptotic error with logarithmically many samples in the dimension, while the discriminative linear classifier may need linearly many, although its asymptotic error is lower.

**Theorem (Ng–Jordan).** Let $Y\in\{0,1\}$ with $p_0\le\mathbb P(Y=1)\le1-p_0$ for a fixed $p_0>0$, and let $X\in\{0,1\}^n$, or $X\in[0,1]^n$ in the continuous case, where naive Bayes fits each $X_i\mid Y=b$ as a univariate Gaussian with class-dependent mean $\mu_{i\mid b}$ and a variance $\sigma_i^2$ shared by both classes (so its discriminant is linear). Let $\mathcal H$ be the class of linear classifiers, let $h_{\mathrm{Dis}}$ minimize the empirical 0–1 error over $\mathcal H$ (logistic regression being its usual computational surrogate), and let $h_{\mathrm{Gen}}$ be naive Bayes fitted by maximum likelihood; write $\epsilon_{\cdot,\infty}$ for the errors of their population versions. Then:

1. $\epsilon_{\mathrm{Dis},\infty}\le\epsilon_{\mathrm{Gen},\infty}$;
2. with high probability $\epsilon(h_{\mathrm{Dis}})\le\epsilon_{\mathrm{Dis},\infty}+O\big(\sqrt{(n/m)\log(m/n)}\big)$, so $m=O(n)$ samples suffice, and order $n$ are necessary in the worst case;
3. if $p_0\le\mathbb P(X_i=1\mid Y=b)\le1-p_0$ (discrete case) or $\sigma_i^2\ge p_0$ (continuous case), then with high probability $\epsilon(h_{\mathrm{Gen}})\le\epsilon_{\mathrm{Gen},\infty}+G\big(O(\sqrt{(\log n)/m})\big)$, where $G(\tau)$ is the probability that the population naive Bayes log-odds $l_{\mathrm{Gen},\infty}(X)$ lies in $[0,\tau n]$ with $Y=1$ or in $[-\tau n,0]$ with $Y=0$. In particular, if $G(\tau)\le\epsilon_0/2+F(\tau)$ with $F(\tau)\to0$ as $\tau\to0$ independently of $n$, then $m=O(\log n)$ samples suffice for $\epsilon(h_{\mathrm{Gen}})\le\epsilon_{\mathrm{Gen},\infty}+\epsilon_0$.

## Expansion

Part 1: the population empirical-risk minimizer over $\mathcal H$ is no worse than any fixed linear rule, including the naive Bayes limit. Part 2: Vapnik's uniform convergence bound for halfspaces, of VC dimension $n+1$. Part 3: Chernoff bounds with a union bound over the $2n+1$ parameters show all estimates are within $O(\sqrt{(\log n)/m})$ of their limits, so $|l_{\mathrm{Gen}}-l_{\mathrm{Gen},\infty}|\le O(n\sqrt{(\log n)/m})$; the two rules can disagree on a correctly classified example only on the event measured by $G$.

## Depends on

- [Logistic form of the naive Bayes posterior](../naive-bayes-classifiers/posterior-true-eq-sigmoid.md)
- [Negative log-likelihood of logistic regression](../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)

## Proof depends on

- [Logistic form of the naive Bayes posterior](../naive-bayes-classifiers/posterior-true-eq-sigmoid.md)
- [Negative log-likelihood of logistic regression](../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)

## Sources

- A. Y. Ng and M. I. Jordan, *On discriminative vs. generative classifiers: A comparison of logistic regression and naive Bayes*, Advances in Neural Information Processing Systems 14 (2001), Section 3 (Propositions 1–2, Lemma 3, Theorem 4 and Corollary 6). [https://proceedings.neurips.cc/paper_files/paper/2001/hash/7b7a53e239400a13bd6be6c91c4f6c4e-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2001/hash/7b7a53e239400a13bd6be6c91c4f6c4e-Abstract.html)
