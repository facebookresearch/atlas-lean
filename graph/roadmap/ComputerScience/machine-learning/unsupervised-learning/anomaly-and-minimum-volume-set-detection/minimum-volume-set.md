# Minimum volume at a prescribed mass

Let $\mathcal X\subseteq\mathbb R^d$ have a σ-algebra $\mathcal B$, a probability measure $P$ and a reference measure $\mu$. Fix $0<\alpha<1$. For a class $\mathcal G\subseteq\mathcal B$, its feasible sets and optimal volume (infimum in $[0,\infty]$) at mass $\alpha$ are

$$
\mathcal G_\alpha=\{G\in\mathcal G:P(G)\ge\alpha\},\qquad
\mu_{\mathcal G,\alpha}=\inf_{G\in\mathcal G_\alpha}\mu(G).
$$

Write $\mu^*_\alpha=\mu_{\mathcal B,\alpha}$. A minimum volume set $G^*_\alpha$ is a measurable set with $P(G^*_\alpha)\ge\alpha$ and $\mu(G^*_\alpha)=\mu^*_\alpha$. A minimizer in $\mathcal G$ must instead belong to $\mathcal G_\alpha$ and attain $\mu_{\mathcal G,\alpha}$. Neither notation for an infimum presupposes an attaining set.

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §1.3, pp. 668-669, (1), and §2, (2)-(3).
