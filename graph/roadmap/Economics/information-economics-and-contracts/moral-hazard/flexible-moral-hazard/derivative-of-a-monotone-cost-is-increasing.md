# The derivative of a monotone cost of distributions is increasing

In the [flexible moral hazard problem](flexible-moral-hazard-problem.md), suppose that $X \subseteq [0, 1]$ and that for every $\mu \in \mathcal{M}$ there is a bounded measurable function $c_\mu : [0, 1] \to \mathbb{R}$ with

$$
\lim_{\epsilon \searrow 0} \frac{1}{\epsilon}\bigl(C(\mu + \epsilon(\mu' - \mu)) - C(\mu)\bigr) = \int_X c_\mu\, d(\mu' - \mu) \quad \text{for every } \mu' \in \mathcal{M},
$$

and that $C$ is monotone: $C(\mu) \ge C(\mu')$ whenever $\mu$ first-order stochastically dominates $\mu'$. Then every $c_\mu$ is increasing: $c_\mu(y) \ge c_\mu(z)$ whenever $y > z$ in $X$.

For $y > z$ the mixture $\mu + \epsilon(\delta_y - \mu)$ first-order dominates $\mu + \epsilon(\delta_z - \mu)$, so by monotonicity the difference of their costs divided by $\epsilon$ is nonnegative; letting $\epsilon \searrow 0$ gives $c_\mu(y) - c_\mu(z) \ge 0$. In particular this holds under smoothness, where each $c_\mu$ is continuous.

## Depends on

- [Flexible moral hazard problem](flexible-moral-hazard-problem.md)

## Proof depends on

No page beyond the model linked under Depends on: the source compares the costs of the mixtures $\mu + \epsilon(\delta_y - \mu)$ and $\mu + \epsilon(\delta_z - \mu)$, the first of which first-order dominates the second, and lets $\epsilon$ tend to 0.

## Sources

- G. Georgiadis, D. Ravid and B. Szentes, "Flexible moral hazard problems", *Econometrica* 92(2) (2024), 387–409, <https://doi.org/10.3982/ecta21383>: Appendix, Lemma 3 with its proof with $c_\mu$ defined on $[0, 1]$, and footnote 8 (the lemma replaces the external monotonicity result in the proof of Corollary 2). Read in the authors' accepted manuscript.
