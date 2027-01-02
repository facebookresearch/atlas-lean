# Feature norm equivalence for linear TD

**Lemma (Bhandari, Russo and Singal, §2, Lemma 1).** Let $\pi$ be a stationary distribution on a finite state space $S$. Suppose the feature vectors $\phi(s)\in\mathbb R^d$ satisfy $\|\phi(s)\|_2\le 1$ for all $s\in S$, and let $\omega>0$ be the smallest eigenvalue of $\Sigma=\sum_{s\in S}\pi(s)\phi(s)\phi(s)^\top$. For $\theta\in\mathbb R^d$ set $V_\theta(s)=\phi(s)^\top\theta$, and for $f:S\to\mathbb R$ set $\|f\|_D=(\sum_{s\in S}\pi(s)f(s)^2)^{1/2}$. Then for every $\theta\in\mathbb R^d$,

$$
\sqrt{\omega}\,\|\theta\|_2\le \|V_\theta\|_D\le \|\theta\|_2.
$$

The squared prediction norm is the quadratic form $\theta^\top\Sigma\theta$. Its lower bound uses the smallest eigenvalue, and its upper bound uses the fact that feature normalization bounds the largest eigenvalue by $1$.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950–973, 2021. <https://doi.org/10.1287/opre.2020.2024>. [arXiv:1806.02450v2](https://arxiv.org/pdf/1806.02450v2), §2, p. 6, Lemma 1 and footnote 5.
