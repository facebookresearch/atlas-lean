# Learning and smoothed analysis: decision trees and DNF

Kalai, Samorodnitsky and Teng showed that under product distributions with randomly perturbed parameters, polynomial-size decision trees are learnable, also agnostically, and DNF formulas are PAC learnable in polynomial time from random examples alone.

**Theorem (Kalai–Samorodnitsky–Teng, 2009).** Fix a constant $c \in (0, 1/4)$. For $\mu \in [0, 1]^n$ let $P_\mu$ be the product distribution on $\{0, 1\}^n$ with $\mathbb{E}_{x \sim P_\mu}[x_i] = \mu_i$. In the smoothed model an adversary chooses $\bar\mu \in [2c, 1 - 2c]^n$ (and the target function), and the actual parameters are $\mu = \bar\mu + \Delta$ with $\Delta$ uniform on $[-c, c]^n$, so that $\mu \in [c, 1 - c]^n$. Then:

1. (Decision trees, realizable) There is a univariate polynomial $q$, depending on $c$, such that for all integers $n, s \ge 1$, reals $\varepsilon, \delta > 0$, every function $f : \{0, 1\}^n \to \{-1, 1\}$ computed by a decision tree of size $s$ and every $\bar\mu \in [2c, 1 - 2c]^n$: with probability at least $1 - \delta$ over $\Delta$ and $m \ge q(ns/(\delta\varepsilon))$ examples $(x_i, f(x_i))$ with $x_i$ drawn independently from $P_\mu$, a polynomial-time algorithm outputs a polynomial threshold function $h$ with $\Pr_{x \sim P_\mu}[h(x) \ne f(x)] \le \varepsilon$.
2. (Decision trees, agnostic) In the same smoothed model, decision trees of size $s$ are agnostically learnable from random examples: for an arbitrary labeling distribution with marginal $P_\mu$, the algorithm outputs, with probability at least $1 - \delta$, a hypothesis with error at most $\mathrm{opt} + \varepsilon$, where $\mathrm{opt}$ is the least error of a size-$s$ tree, in time polynomial in $n$, $s$, $1/\varepsilon$ and $1/\delta$.
3. (DNF) In the same smoothed model, DNF formulas with $s$ terms are PAC learnable from random examples $(x_i, f(x_i))$ to error $\varepsilon$ in time polynomial in $n$, $s$, $1/\varepsilon$ and $1/\delta$.

## Expansion

Write a function as a polynomial in the centered variables $x_i - \mu_i$ (the $\mu$-biased Fourier basis). For a randomly perturbed $\mu$, with high probability over $\Delta$ every heavy coefficient of a polynomial-size decision tree can be detected from random examples, because the perturbation makes each relevant low-degree correlation of the target with the centered variables non-negligible (of order $\mathrm{poly}(\delta/n)$), which replaces the membership queries of the Kushilevitz–Mansour algorithm. Decision trees have small biased-Fourier $L_1$ norm, so finding the heavy coefficients gives a sparse polynomial approximation, whose sign is the output in the realizable case and which yields agnostic learning by $L_1$ polynomial regression on the found coefficients. For DNF, the source proves that the heavy biased-Fourier coefficients of a DNF formula suffice to recover it to accuracy $\varepsilon$, which, combined with the heavy-coefficient finder, gives PAC learning.

Key unstated prerequisites needed before this node is ready for formalization:

- Fourier analysis over $\mu$-biased product distributions.
- Finding heavy Fourier coefficients from random examples under perturbed product distributions.
- Agnostic learning via sparse Fourier approximation and boosting for DNF.

## Depends on

- [Distribution-free PAC learning of DNF formulas](../distribution-free-learning-of-dnf-formulas.md)

## Proof depends on

- [Distribution-free PAC learning of DNF formulas](../distribution-free-learning-of-dnf-formulas.md)
- [The low-degree algorithm as a statistical query learner](../statistical-query-dimension/low-degree-algorithm-statistical-queries.md)

## Sources

- A. T. Kalai, A. Samorodnitsky and S.-H. Teng, "Learning and smoothed analysis", Proceedings of the 50th IEEE Symposium on Foundations of Computer Science (FOCS 2009), 395–404, [doi:10.1109/FOCS.2009.60](https://doi.org/10.1109/FOCS.2009.60) (main theorems: PAC learning of DNF and agnostic learning of decision trees from random examples under smoothed constant-bounded product distributions).
- A. T. Kalai and S.-H. Teng, "Decision trees are PAC-learnable from most product distributions: a smoothed analysis", preprint version of the decision-tree result, [arXiv:0812.0933](https://arxiv.org/abs/0812.0933) (Theorem 1, the realizable decision-tree statement with the parameterization $\bar\mu \in [2c, 1 - 2c]^n$, $c \in (0, 1/4)$, and sample size $q(ns/(\delta\varepsilon))$).
