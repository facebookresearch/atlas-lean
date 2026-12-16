# Online mirror descent with a Legendre function

Take a [Legendre function](legendre-function.md) $F : \bar D \to \mathbb R$ on the closure of a nonempty open convex
set $D \subseteq \mathbb R^d$, with dual space $D^* = \nabla F(D)$, a compact convex set $K \subseteq \bar D$ with
$K \cap D \neq \emptyset$, and a real $\eta > 0$. Online mirror descent with $F$ and learning rate $\eta$, driven by vectors
$g_1, g_2, \dots \in \mathbb R^d$ such that $\nabla F(x_t) - \eta g_t \in D^*$ at every round, is the sequence of points
$x_1, x_2, \dots$ of $K \cap D$ given by:

- $x_1$ is a point of $K \cap D$ at which $F$ attains its minimum over $K$;
- for $t = 1, 2, \dots$, $w_{t+1} = \nabla F^*\big(\nabla F(x_t) - \eta g_t\big)$, the point of $D$ with
  $\nabla F(w_{t+1}) = \nabla F(x_t) - \eta g_t$ (see the
  [gradient of the conjugate](gradient-of-the-conjugate-of-a-legendre-function.md)), and $x_{t+1}$ is the
  [Bregman projection](bregman-projection-onto-a-closed-convex-set.md) of $w_{t+1}$ onto $K$.

When the forecaster plays $x_t$ against a loss $\ell_t$ on $K$, online mirror descent takes for $g_t$ a subgradient of
$\ell_t$ at $x_t$, that is, a vector $g$ with $\ell_t(x_t) - \ell_t(y) \le g^{\top}(x_t - y)$ for every $y \in K$; online
stochastic mirror descent takes for $g_t$ a random estimate of such a subgradient.

## Depends on

- [Legendre function](legendre-function.md)
- [Gradient of the conjugate of a Legendre function](gradient-of-the-conjugate-of-a-legendre-function.md)
- [Bregman projection onto a closed convex set](bregman-projection-onto-a-closed-convex-set.md)

## Proof depends on

None.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, the algorithm OMD and the consistency condition (5.3), p. 71, with the rewriting (5.4) of its gradient step, and Section 5.3, the algorithm OSMD, p. 75, with a random estimate in place of the subgradient; subgradients are the source's Definition 5.1, p. 69. The source takes $F$ on a set $D \supset K$; the definition takes $K \subseteq \bar D$ with $K \cap D \neq \emptyset$, the hypotheses of Lemma 5.2 (pp. 70–71). The source notes, without a proof, that the minimizer $x_1$ of $F$ over $K$ lies in $K \cap D$; the definition takes $x_1$ to be such a point.
