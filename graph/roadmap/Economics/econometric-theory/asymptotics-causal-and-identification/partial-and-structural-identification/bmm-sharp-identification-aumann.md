# Beresteanu-Molchanov-Molinari sharp identification via Aumann expectation

Beresteanu, Molchanov and Molinari showed that when a model's predictions form a random closed set of outcomes or moments, the sharp identified set consists of parameters for which the observed conditional mean lies in the conditional Aumann expectation, a support-function condition checkable by convex programming.

**Setting.** An observed random vector $y\in\mathbb{R}^d$ and covariates $x$. For each $\theta\in\Theta$ the model predicts a nonempty, integrably bounded random closed set $Q_\theta\subseteq\mathbb{R}^d$ and asserts only that $\mathbb{E}[y\mid x]=\mathbb{E}[q\mid x]$ for some selection $q$ of $Q_\theta$ (convex moment predictions). The underlying probability space is nonatomic conditional on $x$, so the conditional Aumann expectation $\mathbb{E}[Q_\theta\mid x]$ is convex and compact. Write $h(Q,u)=\sup_{q\in Q}u'q$.

**Theorem (Beresteanu, Molchanov and Molinari 2011).** The sharp identified set is

$$
\Theta_I=\Big\{\theta\in\Theta:\ u'\mathbb{E}[y\mid x]\le\mathbb{E}[h(Q_\theta,u)\mid x]\ \text{for all } u\in\mathbb{S}^{d-1},\ x\text{-a.s.}\Big\},
$$

equivalently $\theta\in\Theta_I$ if and only if $\max_{\|u\|\le 1}\big(u'\mathbb{E}[y\mid x]-\mathbb{E}[h(Q_\theta,u)\mid x]\big)=0$ almost surely, a concave maximization in $u$. Applications include finite games with multiple mixed-strategy equilibria and best linear prediction with interval data.

## Expansion

- Show the set of conditional means attainable by selections of $Q_\theta$ is the conditional Aumann expectation.
- Use nonatomicity to obtain convexity and compactness of that expectation.
- Apply the support-function characterization of membership in a compact convex set and the identity between the support function of the Aumann expectation and the expected support function.

## Depends on

- [Random closed sets, selections and Aumann expectation](random-set-aumann-expectation.md)
- [Identified set and sharpness](identified-set-and-sharp-bounds.md)

## Proof depends on

None.

## Sources

- [A. Beresteanu, I. Molchanov and F. Molinari, Sharp Identification Regions in Models With Convex Moment Predictions, Econometrica 79 (2011), 1785-1821](https://doi.org/10.3982/ecta8680)
