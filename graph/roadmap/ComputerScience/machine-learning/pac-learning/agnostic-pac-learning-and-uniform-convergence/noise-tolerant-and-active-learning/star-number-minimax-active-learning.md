# Star number characterizes minimax label complexity of active learning

Under bounded noise, the minimax label complexity of active learning is at least of order $\min(\mathfrak{s}, 1/\varepsilon) + d$ and at most of order $d \min(\mathfrak{s}, 1/\varepsilon)$ up to logarithms, so finite star number is what makes polylogarithmic label complexity possible.

Let $C$ be a class of classifiers of VC dimension $d \ge 1$. The star number $\mathfrak{s}(C)$ is the largest $s$ such that there are $h_0 \in C$ and points $x_1, \dots, x_s$ such that for each $i$ some $h_i \in C$ disagrees with $h_0$ at $x_i$ and agrees with it at every other $x_j$ (with $\mathfrak{s} = \infty$ if no maximum exists). For $\beta \in [0, 1/2)$ let $\operatorname{BN}(\beta)$ be the distributions whose Bayes classifier $h^\star$ lies in $C$ and with $P(Y \ne h^\star(X) \mid X) \le \beta$ almost surely, and let $\Lambda_{\mathrm{BN}(\beta)}(\varepsilon, \delta)$ be the minimax number of label requests (unlabeled data free) guaranteeing excess error at most $\varepsilon$ with probability at least $1 - \delta$.

**Theorem (Hanneke-Yang).** For each fixed $\beta \in (0, 1/2)$ there are constants $c_\beta, C_\beta > 0$ such that for $\varepsilon, \delta \in (0, 1/8)$,

$$
c_\beta\Big( \min\Big\{\mathfrak{s}, \frac{1}{\varepsilon}\Big\} + d + \log\frac{1}{\delta} \Big) \le \Lambda_{\mathrm{BN}(\beta)}(\varepsilon, \delta) \le C_\beta\, d\, \min\Big\{\mathfrak{s}, \frac{1}{\varepsilon}\Big\}\, \operatorname{polylog}\Big(\frac{1}{\varepsilon\delta}\Big).
$$

Consequently $\Lambda_{\mathrm{BN}(\beta)}(\varepsilon, \delta)$ is polylogarithmic in $1/\varepsilon$ if and only if $\mathfrak{s} < \infty$.

## Expansion

The upper bound analyzes a disagreement-based algorithm whose label complexity is controlled by the distribution-free bound $\sup_P \theta_P(\varepsilon) \le \min\{\mathfrak{s}, 1/\varepsilon\}$ on the disagreement coefficient, a combinatorial lemma relating disagreement regions to stars, multiplied by the VC dimension from uniform convergence on the disagreement region. The lower bound embeds a star of size $\min\{\mathfrak{s}, 1/\varepsilon\}$ into bounded-noise distributions in which each label informs about one leaf only, and adds the usual VC and confidence terms. The two sides differ by a factor of order $d$, which is why the result is a two-sided estimate rather than an equivalence. A good expansion adds pages for the star number and the disagreement-coefficient bound.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Disagreement-coefficient bounds on the label complexity of active learning](disagreement-coefficient-label-complexity.md)

## Proof depends on

- [Disagreement-coefficient bounds on the label complexity of active learning](disagreement-coefficient-label-complexity.md)
- [Assouad's lemma for one deterministic estimator](../../../../../Probability/statistical-estimation/minimax-lower-bounds/mul-one-sub-le-four-mul-i-sup.md)

## Sources

- Steve Hanneke, Liu Yang, *Minimax analysis of active learning*, Journal of Machine Learning Research 16 (2015), Section 5.1 (upper and lower bounds under bounded noise via the star number). [https://www.jmlr.org/papers/v16/hanneke15a.html](https://www.jmlr.org/papers/v16/hanneke15a.html)
