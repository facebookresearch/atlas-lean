# Regret of online mirror descent with a Legendre function

Take a [Legendre function](legendre-function.md) $F : \bar D \to \mathbb R$ on the closure of a nonempty open convex
set $D \subseteq \mathbb R^d$, with dual space $D^*$, a compact convex set $K \subseteq \bar D$ with $K \cap D \neq \emptyset$,
and a real $\eta > 0$. Fix a family $\mathcal L$ of functions on $K$, each with a subgradient $\nabla \ell(x)$ chosen at every
point $x \in K$, such that $\nabla F(x) - \eta \nabla \ell(x) \in D^*$ for all $x \in K \cap D$ and $\ell \in \mathcal L$. For
losses $\ell_1, \dots, \ell_n \in \mathcal L$, let $x_1, \dots, x_n$ be
[online mirror descent](online-mirror-descent-with-a-legendre-function.md) with $F$ and learning rate $\eta$, driven by
$g_t = \nabla \ell_t(x_t)$. Then for every $x \in K$,

$$
\sum_{t=1}^{n} \ell_t(x_t) - \sum_{t=1}^{n} \ell_t(x)
\le \frac{F(x) - F(x_1)}{\eta}
+ \frac{1}{\eta} \sum_{t=1}^{n} D_{F^*}\big(\nabla F(x_t) - \eta \nabla \ell_t(x_t),\ \nabla F(x_t)\big),
$$

where $D_{F^*}$ is the Bregman divergence built from the conjugate $F^*$ on $D^*$ (see the
[gradient of the conjugate](inverse-gradient-and-bregman-duality.md)).

## Depends on

- [Legendre function](legendre-function.md)
- [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Bregman divergence (prox-function) of a distance-generating function](bregman.md)
- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)

## Proof depends on

- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)
- [Gradient of the conjugate of a Legendre function](inverse-gradient-and-bregman-duality.md)
- [Bregman projection onto a closed convex set](bregman-projection-onto-a-closed-convex-set.md)
- [Three-point identity for Bregman divergences](bregman-three-point.md)
- [Optimality criterion for convex problems](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [First-order condition for convexity](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, Theorem 5.3, p. 72, and its proof, pp. 72–73. Theorem 5.3 takes $F$ on $\bar D \supset K$; the condition $K \cap D \neq \emptyset$ comes from the source's description of the method (p. 71).
