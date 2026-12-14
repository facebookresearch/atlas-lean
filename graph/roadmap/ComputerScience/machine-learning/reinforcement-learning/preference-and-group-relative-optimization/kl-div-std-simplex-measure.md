# Kullback–Leibler divergence of probability vectors on a finite set

Let $A$ be a finite set
with a σ-algebra in which every singleton is measurable, and let $p$ and $q$ be probability
vectors on $A$. If $p$ is absolutely continuous with respect to $q$, that is, $q(a) = 0$ implies
$p(a) = 0$, then the Kullback–Leibler divergence (Mathlib's `klDiv`) of the laws of $p$ and $q$
(`stdSimplexMeasure`) is the finite value

$$\mathrm{KL}(p \,\|\, q) = \sum_{a \in A} p(a) \log \frac{p(a)}{q(a)},$$

with the natural logarithm, where a term with $p(a) = 0$ is $0$; otherwise
$\mathrm{KL}(p \,\|\, q) = \infty$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 3, uses the divergence $D_{\mathrm{KL}}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$ of action distributions; it does not state this formula or these conventions.
