# Online gradient descent with two-point bandit feedback

Let $d \ge 1$, let $\mathcal K \subseteq \mathbb R^d$ be closed and
[convex](../../../../../Geometry/convex-geometry/convex-set.md), with $r \mathbb B \subseteq \mathcal K \subseteq R \mathbb B$
for some reals $0 < r \le R$, where $\mathbb B$ denotes the closed unit ball of the Euclidean norm $\|\cdot\|$, and let
$0 < \delta \le r$ and $\eta > 0$. Write $\mathcal K_\delta = (1 - \delta / r) \mathcal K$, which is nonempty, closed and
convex since $0 \in \mathcal K$. For loss functions $\ell_1, \ell_2, \dots : \mathbb R^d \to \mathbb R$, online gradient descent with
two-point feedback, with radius $\delta$ and learning rate $\eta$, is the randomized forecaster that starts from
$x_1 = 0$ and, in each round $t = 1, 2, \dots$:

1. draws a direction $S_t$ with the
   [uniform law on the unit sphere](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)
   $\mathbb S = \{u \in \mathbb R^d : \|u\| = 1\}$, independently of the earlier rounds;
2. observes the two values $\ell_t(X_t^+)$ and $\ell_t(X_t^-)$ at the points $X_t^{\pm} = x_t \pm \delta S_t$;
3. plays the point $\tilde X_t$, equal to $X_t^+$ or to $X_t^-$ with probability $1/2$ each, independently of everything
   else;
4. moves to

$$
x_{t+1} = P_{\mathcal K_\delta}\big(x_t - \eta\, \tilde g_t\big),
\qquad
\tilde g_t = \frac{d}{2 \delta} \big(\ell_t(X_t^+) - \ell_t(X_t^-)\big) S_t ,
$$

where $P_{\mathcal K_\delta}$ is the
[nearest-point projection](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md) onto
$\mathcal K_\delta$. The vector $\tilde g_t$ estimates a gradient from the two values observed in round $t$.

## Depends on

- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Sphere Law](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)
- [Nearest-point projection onto a convex set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

None.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 6.1: the algorithm OSGD, p. 90, with the gradient estimate (6.1) built from two values, p. 90, run with that estimate on the shrunken set $(1 - \delta / r) \mathcal K$ as in Theorem 6.1, p. 93. The source leaves open how the played point is picked from the two queried points; the definition picks each with probability $1/2$, which is what the proof of Theorem 6.1 (p. 94) uses. The source fixes only $\delta > 0$; the definition takes $\delta \le r$, without which the factor $1 - \delta / r$ is negative.
