# Agnostic learning of halfspaces via L1 polynomial regression

Kalai, Klivans, Mansour and Servedio showed that L1 polynomial regression agnostically learns any class well approximated in L1 by low-degree polynomials, and hence learns halfspaces agnostically under the uniform distribution on the hypercube.

**Theorem (Kalai–Klivans–Mansour–Servedio, 2008).** Let $X = \{-1, 1\}^n$ (or $\mathbb{R}^n$), let $\mathcal{D}$ be a distribution on $X \times \{-1, 1\}$ with marginal $\mathcal{D}_X$, and let $C$ be a class of functions $X \to \{-1, 1\}$. Suppose that for some degree $d$ and $\varepsilon > 0$, every $c \in C$ has a real polynomial $p_c$ of degree at most $d$ with $\mathbb{E}_{\mathcal{D}_X}|p_c(x) - c(x)| \le \varepsilon$. Let $\mathrm{opt} = \inf_{c \in C}\Pr_{\mathcal{D}}[c(x) \ne y]$. Then the following algorithm, with $m = \mathrm{poly}(n^d, 1/\varepsilon, \log(1/\delta))$ samples, outputs with probability at least $1 - \delta$ a hypothesis $h$ with $\Pr_{\mathcal{D}}[h(x) \ne y] \le \mathrm{opt} + \varepsilon$: find, by linear programming, a polynomial $p$ of degree at most $d$ minimizing $\frac1m\sum_j |p(x_j) - y_j|$, and output $h(x) = \mathrm{sign}(p(x) - \theta)$ for the threshold $\theta \in [-1, 1]$ minimizing the empirical error. The number of arithmetic operations is $\mathrm{poly}(n^d, 1/\varepsilon, \log(1/\delta))$. For halfspaces under the uniform distribution on $\{-1, 1\}^n$ the hypothesis holds with $d = O(1/\varepsilon^4)$, so halfspaces are agnostically learnable under this distribution in time $n^{O(1/\varepsilon^4)}\log(1/\delta)$.

## Expansion

For any polynomial $p$ and labels in $\{-1, 1\}$, a uniformly random threshold $\theta \in [-1, 1]$ gives $\mathbb{E}_\theta\Pr[\mathrm{sign}(p(x) - \theta) \ne y] \le \frac12\mathbb{E}|p(x) - y|$, since the threshold separates $p(x)$ from $y$ with probability at most $|p(x) - y|/2$; so the best threshold has error at most half the $L_1$ loss. For the best $c$, $\mathbb{E}|p_c(x) - y| \le \mathbb{E}|c(x) - y| + \varepsilon = 2\,\mathrm{opt} + \varepsilon$. Generalization: the minimizer is taken over polynomials clipped to $[-1, 1]$-valued predictions in the analysis, and the class of thresholded degree-$d$ polynomials has VC dimension at most $n^{O(d)}$, so uniform convergence over the clipped $L_1$ loss and over thresholds holds with $m$ samples. The halfspace bound uses that every halfspace has Fourier concentration $\sum_{|S| > d}\hat f(S)^2 = O(1/\sqrt d)$ (Klivans–O'Donnell–Servedio), which gives an $L_2$, hence $L_1$, approximation of error $\varepsilon$ at degree $O(1/\varepsilon^4)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The random-threshold lemma relating classification error to $L_1$ approximation.
- Uniform convergence for clipped $L_1$ losses of low-degree polynomials and for their thresholds.
- Fourier concentration of halfspaces on the hypercube.

## Depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)
- [The low-degree algorithm as a statistical query learner](../statistical-query-dimension/low-degree-algorithm-statistical-queries.md)

## Sources

- A. T. Kalai, A. R. Klivans, Y. Mansour and R. A. Servedio, "Agnostically learning halfspaces", SIAM Journal on Computing 37(6) (2008), 1777–1805, [doi:10.1137/060649057](https://doi.org/10.1137/060649057) (main theorem on $L_1$ polynomial regression and its halfspace corollary under the uniform distribution).
