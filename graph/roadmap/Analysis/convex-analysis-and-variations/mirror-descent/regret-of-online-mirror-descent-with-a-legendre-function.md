# Regret of online mirror descent with a Legendre function

Let $F : \bar D \to \mathbb R$ be a [Legendre function](legendre-function.md) on the closure of a nonempty open convex set
$D \subseteq \mathbb R^d$, with dual space $D^*$, let $K \subseteq \bar D$ be a compact convex set with $K \cap D \neq \emptyset$,
and let $\eta > 0$. Let $\mathcal L$ be a set of functions on $K$, each with a subgradient $\nabla \ell(x)$ chosen at every
point $x \in K$, such that $\nabla F(x) - \eta \nabla \ell(x) \in D^*$ for all $x \in K \cap D$ and $\ell \in \mathcal L$. For
losses $\ell_1, \dots, \ell_n \in \mathcal L$, let $x_1, \dots, x_n$ be
[online mirror descent](online-mirror-descent-with-a-legendre-function.md) with $F$ and learning rate $\eta$, driven by
$g_t = \nabla \ell_t(x_t)$. Then for every $x \in K$,

$$
\sum_{t=1}^{n} \ell_t(x_t) - \sum_{t=1}^{n} \ell_t(x)
\le \frac{F(x) - F(x_1)}{\eta}
+ \frac{1}{\eta} \sum_{t=1}^{n} D_{F^*}\big(\nabla F(x_t) - \eta \nabla \ell_t(x_t),\ \nabla F(x_t)\big),
$$

where $D_{F^*}$ is the Bregman divergence of the conjugate $F^*$, defined on $D^*$ by the
[gradient of the conjugate](gradient-of-the-conjugate-of-a-legendre-function.md).

## Depends on

- [Legendre function](legendre-function.md)
- [Gradient of the conjugate of a Legendre function](gradient-of-the-conjugate-of-a-legendre-function.md)
- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)

## Proof depends on

- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)
- [Gradient of the conjugate of a Legendre function](gradient-of-the-conjugate-of-a-legendre-function.md)
- [Bregman projection onto a closed convex set](bregman-projection-onto-a-closed-convex-set.md)
- [Three-point identity for Bregman divergences](bregman-three-point.md)
- [Optimality criterion for convex problems](../first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [First-order condition for convexity](../first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, Theorem 5.3, p. 72, and its proof, pp. 72–73, which uses the subgradient inequality, the three-point form of $D_F$, the generalized Pythagorean inequality of Lemma 5.2, the nonnegativity of $D_F$, the identity (5.2) and the first-order optimality of $x_1$. The source takes $F$ on a set $D \supset K$; the statement takes $K \subseteq \bar D$ with $K \cap D \neq \emptyset$, the hypotheses of Lemma 5.2 (pp. 70–71), which the proof applies and which the source's example of the negative entropy on the simplex (p. 72) needs.
