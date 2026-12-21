# Legendre function

Take a nonempty open [convex set](../../../../Geometry/convex-geometry/convex-set.md) $D \subseteq \mathbb R^d$ with closure $\bar D$. A Legendre function on $\bar D$
is a function $F : \bar D \to \mathbb R$, continuous on $\bar D$, such that

1. $F$ is continuously differentiable on $D$ and strictly convex on $\bar D$;
2. $\|\nabla F(x)\| \to \infty$ as $x \in D$ tends to any point of $\bar D \setminus D$, where $\nabla F$ is the
   [gradient](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) and $\|\cdot\|$ is any norm on $\mathbb R^d$ (all norms give the same condition).

The Bregman divergence of a Legendre function $F$ is the [Bregman divergence](bregman.md) of $F$ with the derivative
$\nabla F$,

$$
D_F(x, y) = F(x) - F(y) - (x - y)^{\top} \nabla F(y), \qquad x \in \bar D,\ y \in D ,
$$

and the image $D^* = \nabla F(D)$ of $D$ under the gradient is called the dual space.

## Depends on

- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Bregman divergence (prox-function) of a distance-generating function](bregman.md)

## Proof depends on

None.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, Definition 5.3, p. 70, and its footnote saying that any norm may be used. The source writes that $F$ is strictly convex without naming the set; the definition takes strict convexity on $\bar D$, the domain of $F$.
