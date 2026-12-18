# Disagreement coefficient bounds on active label complexity

Hanneke introduced the disagreement coefficient and bounded the label complexity of the A-squared agnostic active learning algorithm by its square times a ratio of noise to accuracy, explaining when active learning helps.

**Theorem (Hanneke, 2007).** Let $H$ have VC dimension $d < \infty$ and $D$ be a distribution on $X \times \{0,1\}$ whose best error $\nu = \min_{h \in H}\mathrm{err}_D(h)$ is attained by $h^*$. For $r > 0$ let $B(h^*, r) = \{h \in H : \Pr_{D_X}[h(x) \ne h^*(x)] \le r\}$ and define the disagreement coefficient

$$
\theta = \max\left\{1,\ \sup_{r > \nu + \varepsilon} \frac{\Pr_{D_X}[\mathrm{DIS}(B(h^*, r))]}{r}\right\} \in [1, \infty],
$$

where $\mathrm{DIS}(V)$ is the set of points on which two hypotheses of $V$ disagree. The maximum with $1$ makes $\log\theta \ge 0$ well defined; in particular, when the disagreement region has mass $0$ (for instance, a class with a single hypothesis) the coefficient is $1$.

There is an absolute constant $c$ such that for all $0 < \varepsilon, \delta < 1/2$ with $\theta < \infty$, the algorithm $A^2$ outputs with probability at least $1 - \delta$ a hypothesis with error at most $\nu + \varepsilon$ after requesting at most

$$
c\,\theta^2\left(1 + \frac{\nu^2}{\varepsilon^2}\right)\left(d\log\theta + \log\frac{\log(1/\varepsilon)}{\delta}\right)\log\frac1\varepsilon
$$

labels.

## Expansion

Analyze $A^2$ in phases in which the radius of the version space around $h^*$ shrinks by a constant factor. In a phase where every surviving hypothesis lies in $B(h^*, r)$, the disagreement region has mass at most $\theta r$, so conditional sampling on it costs only a $\theta r$ fraction of the unlabeled sample; the number of labels needed to estimate conditional errors to the precision required to shrink the radius by a constant factor is $O(\theta^2(1 + \nu^2/r^2)(d\log\theta + \log(1/\delta')))$ by relative uniform convergence on the disagreement region. Summing over the $O(\log(1/\varepsilon))$ phases and union-bounding the confidence gives the result.

Key unstated prerequisites needed before this node is ready for formalization:

- The algorithm $A^2$ and its elimination rule on disagreement regions.
- The disagreement coefficient and the bound $\Pr[\mathrm{DIS}(B(h^*, r))] \le \theta r$.
- Uniform convergence of conditional error estimates on the disagreement region.

## Depends on

- [Agnostic active learning (A^2)](agnostic-active-learning-a2.md)

## Proof depends on

- [Agnostic active learning (A^2)](agnostic-active-learning-a2.md)
- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Sources

- S. Hanneke, "A bound on the label complexity of agnostic active learning", Proceedings of the 24th International Conference on Machine Learning (ICML 2007), 353–360, [doi:10.1145/1273496.1273541](https://doi.org/10.1145/1273496.1273541) (main label-complexity bound for $A^2$ in terms of the disagreement coefficient).
