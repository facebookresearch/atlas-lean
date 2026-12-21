# Gradient of the conjugate of a Legendre function

Let $F : \bar D \to \mathbb R$ be a [Legendre function](legendre-function.md) on the closure of a nonempty open convex set
$D \subseteq \mathbb R^d$, with dual space $D^* = \nabla F(D)$, and let
$F^*(u) = \sup_{x \in \bar D} \big(u^{\top} x - F(x)\big)$ be its [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md) (with $F = +\infty$ outside
$\bar D$). Then:

1. $F^{**}$ agrees with $F$ on $\bar D$;
2. $F^*$ is differentiable at every point of $D^*$, $\nabla F$ is a bijection from $D$ onto $D^*$, and the inverse of
   $\nabla F$ is the restriction of $\nabla F^*$ to $D^*$;
3. for every two points $x, y \in D$,

$$
D_F(x, y) = D_{F^*}\big(\nabla F(y), \nabla F(x)\big),
$$

where $D_{F^*}(u, v) = F^*(u) - F^*(v) - (u - v)^{\top} \nabla F^*(v)$ for $u, v \in D^*$ is the Bregman divergence of
$F^*$.

## Depends on

- [Legendre function](legendre-function.md)
- [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

- [Legendre function](legendre-function.md)
- [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Fenchel–Moreau theorem](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)
- [Fenchel–Young inequality and its equality case](../../../../Economics/general-equilibrium/existence-of-competitive-equilibrium/variational-inequalities-and-walrasian-equilibrium/fenchel-young-inequality-and-its-equality-case.md)
- [First-order condition for convexity](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Optimality criterion for convex problems](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)

## Expansion

Link the criterion that a convex function with a single subgradient at an interior point of its domain is differentiable there, a step towards the differentiability of $F^*$ on $D^*$. For the proof of Lemma 5.1 (p. 70), the monograph cites N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (2006), Proposition 11.1 (not read; unverified).

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, Lemma 5.1 and equation (5.2), p. 70, which refers for a proof to N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (2006), Proposition 11.1 (not read; unverified). The Legendre–Fenchel transform is the source's Definition 5.2, p. 69.
