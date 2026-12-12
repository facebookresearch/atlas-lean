# Baxter model of inductive bias learning

Baxter introduced a model of learning a shared inductive bias from many related tasks drawn from an environment, and proved uniform convergence bounds showing that the number of examples needed per task decreases as the number of tasks grows.

**Theorem (Baxter, 2000).** Let $X$ and $Y$ be separable metric spaces, let $\mathcal{P}$ be the set of probability distributions on $X \times Y$, let $Q$ be a probability measure on $\mathcal{P}$ (the environment), and let $\ell$ be a loss with values in $[0, 1]$. A hypothesis space family $\mathbb{H} = \{\mathcal{H}\}$ is a set of nonempty hypothesis classes of functions $X \to Y$, assumed permissible (a measurability condition specified in the source, which makes the suprema below measurable). For $\mathcal{H} \in \mathbb{H}$ let $\mathrm{er}_Q(\mathcal{H}) = \mathbb{E}_{P \sim Q}\inf_{h \in \mathcal{H}}\mathbb{E}_P\,\ell(h(x), y)$. A learner receives an $(n, m)$-sample: $n$ tasks $P_1, \ldots, P_n$ drawn i.i.d. from $Q$ and $m$ i.i.d. examples from each; let $\widehat{\mathrm{er}}_{\mathbf{z}}(\mathcal{H}) = \frac1n\sum_{i=1}^n\inf_{h \in \mathcal{H}}\frac1m\sum_{j=1}^m\ell(h(x_{ij}), y_{ij})$ be the average over the $n$ tasks of the empirical *infimum* loss in $\mathcal{H}$, as in the source's Theorem 2. The infimum need not be attained (for constant predictors $h_a \equiv a$, $a \in (0, 1]$, labels $0$ and squared loss it is $0$ with no minimizer), so no empirical risk minimizer is assumed or claimed. Let $\mathcal{C}(\varepsilon, \mathbb{H}^*_\ell)$ and $\mathcal{C}(\varepsilon, \mathbb{H}^n_\ell)$ be the capacities defined in the source: suprema, over all distributions on the relevant domain, of the $\varepsilon$-covering numbers in the corresponding $L^1$ pseudo-metrics of the induced class $\{P \mapsto \inf_{h \in \mathcal{H}}\mathbb{E}_P\ell\}$ and of the $n$-fold loss class $\{(h_1, \ldots, h_n) : h_i \in \mathcal{H}\}$, respectively, over $\mathcal{H} \in \mathbb{H}$. For all $\varepsilon, \delta \in (0, 1)$, if

$$
n \ge \max\left\{\frac{256}{\varepsilon^2}\ln\frac{8\,\mathcal{C}(\varepsilon/32, \mathbb{H}^*_\ell)}{\delta},\ \frac{64}{\varepsilon^2}\right\} \quad\text{and}\quad m \ge \max\left\{\frac{256}{n\varepsilon^2}\ln\frac{8\,\mathcal{C}(\varepsilon/32, \mathbb{H}^n_\ell)}{\delta},\ \frac{64}{\varepsilon^2}\right\},
$$

then with probability at least $1 - \delta$ over the $(n, m)$-sample, every $\mathcal{H} \in \mathbb{H}$ satisfies $\mathrm{er}_Q(\mathcal{H}) \le \widehat{\mathrm{er}}_{\mathbf{z}}(\mathcal{H}) + \varepsilon$. In particular, if $\ln\mathcal{C}(\varepsilon/32, \mathbb{H}^n_\ell) \le a + nb$ for numbers $a, b \ge 0$ (shared capacity $a$, per-task capacity $b$), the condition on $m$ holds whenever $m \ge \max\bigl\{\frac{256}{\varepsilon^2}\bigl(b + \frac{a + \ln(8/\delta)}{n}\bigr),\ \frac{64}{\varepsilon^2}\bigr\}$: the number of examples per task decreases with $n$ toward the per-task term, but never below the floor $64/\varepsilon^2$.

## Expansion

The bound splits into two uniform-convergence problems. At the level of tasks, with $n$ tasks drawn from $Q$, empirical averages of $\inf_{h \in \mathcal{H}}\mathbb{E}_{P_i}\ell$ converge uniformly over $\mathbb{H}$ by a covering-number argument for the induced class $\mathbb{H}^*_\ell$. At the level of examples, with $m$ examples per task, the average over tasks of the empirical losses converges uniformly over all $n$-tuples $(h_1, \ldots, h_n)$ in a common $\mathcal{H}$, by a covering argument for $\mathbb{H}^n_\ell$ on $nm$ points, which is where the division by $n$ comes from. Combining both with a union bound gives the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Environments of tasks, hypothesis space families and the bias-learning risk.
- Covering numbers of $n$-fold loss classes and of induced task-level classes.
- Two-level uniform convergence (tasks and examples).

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- J. Baxter, "A model of inductive bias learning", Journal of Artificial Intelligence Research 12 (2000), 149–198, [doi:10.1613/jair.731](https://doi.org/10.1613/jair.731) (Theorem 2, conditions (21) and (22), with logarithms to base $e$; capacities in Definition 4; permissibility in Appendix D).
