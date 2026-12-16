# Regret of online gradient descent with two-point bandit feedback

Let $d \ge 1$, let $\mathcal K \subseteq \mathbb R^d$ be closed and
[convex](../../../../../Geometry/convex-geometry/convex-set.md), with $r \mathbb B \subseteq \mathcal K \subseteq R \mathbb B$
for some reals $0 < r \le R$, where $\mathbb B$ denotes the closed unit ball of the Euclidean norm $\|\cdot\|$, and let
$G > 0$ and $n \ge 1$. Let $\ell_1, \dots, \ell_n : \mathbb R^d \to \mathbb R$ be convex, continuously differentiable and $G$-Lipschitz
($|\ell_t(x) - \ell_t(y)| \le G \|x - y\|$ for all $x, y$), fixed before play. For every $0 < \delta \le r$ and every
$\eta > 0$, [online gradient descent with two-point feedback](online-gradient-descent-with-two-point-feedback.md) on
$\mathcal K$ with radius $\delta$ and learning rate $\eta$ queries and plays only points of $\mathcal K$, and the points
$\tilde X_t$ it plays satisfy

$$
\mathbb E \sum_{t=1}^{n} \ell_t(\tilde X_t) - \min_{x \in \mathcal K} \sum_{t=1}^{n} \ell_t(x)
\le \frac{R^2}{\eta} + \eta\, (G d)^2\, n + \delta \Big(3 + \frac{R}{r}\Big) G n .
$$

With $\eta = R / (G d \sqrt n)$ the right side is $2 R G d \sqrt n + \delta (3 + R / r) G n$, which tends to
$2 R G d \sqrt n$ as $\delta \to 0$.

## Depends on

- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Online gradient descent with two-point bandit feedback](online-gradient-descent-with-two-point-feedback.md)

## Proof depends on

- [Online gradient descent with two-point bandit feedback](online-gradient-descent-with-two-point-feedback.md)
- [Gradient of a ball average as a sphere average](gradient-of-a-ball-average-as-a-sphere-average.md)
- [One-round descent inequality for projected gradient steps](../../../online-learning-and-boosting/anytime-online-gradient-descent/ogd-descent-step.md)
- [The convex projection is $1$-Lipschitz](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [The convex projection fixes the points of the set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-self-of-mem.md)
- [The convex projection lies in the set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-mem.md)
- [First-order condition for convexity](../../../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Integrals of convex functions are convex](../../../../../Analysis/convex-analysis-and-variations/operations-preserving-convexity/integrals-of-convex-functions-are-convex.md)
- [Solid Angle](../../../../../Geometry/euclidean-geometry/solid-and-spherical/solid-angles/solid-angle.md)
- [Solid angles are invariant under linear isometric equivalences](../../../../../Geometry/euclidean-geometry/solid-and-spherical/solid-angles/measure-of-cones/solid-angle-image-linear-isometry-equiv.md)
- [Cond Exp Given comp prod ae eq of indep Fun](../../../../../Probability/foundations/conditional-expectation/cond-exp-given-comp-prod-ae-eq-of-indep.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 6.1, Theorem 6.1, p. 93, and its proof, p. 94. The proof checks that the queried points lie in $\mathcal K$, applies Lemma 6.3 (p. 92) with $\xi = \delta / r$ to pass to the losses averaged over balls of radius $\delta$, whose gradients the estimates match in expectation by Lemma 6.2 (p. 91), bounds $\|\tilde g_t\| \le G d$ (p. 93), and applies the regret bound of online mirror descent, Theorem 5.5 (p. 75), with the squared Euclidean norm. The source fixes only $\delta > 0$; its proof needs $\delta \le r$, since Lemma 6.3 requires $\xi \le 1$. The source prints the tuned rate with a symbol $D$ that it does not define; with the dimension $d$ in its place the first two terms are equal and add up to the stated $2 R G d \sqrt n$, and the statement gives the tuned bound for each $\delta$ rather than only as $\delta \to 0$. Chapter 6 (p. 88) takes losses defined on $\mathcal K$ and chosen by an adversary, and bounds the pseudo-regret; the statement takes losses defined on $\mathbb R^d$, as in Lemma 6.2, and fixed before play, so that the left side above equals the pseudo-regret. Theorem 6.1 takes differentiable losses; the statement takes continuously differentiable ones, a special case, so that Lemma 6.2 applies with the hypothesis its proof uses.
