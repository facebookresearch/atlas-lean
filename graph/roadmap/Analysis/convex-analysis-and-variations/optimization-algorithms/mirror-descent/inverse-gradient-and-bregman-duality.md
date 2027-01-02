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
- [Fenchel biconjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-biconj.md)
- [Bregman divergence (prox-function) of a distance-generating function](bregman.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [The dot product with a fixed vector](../../../real-functions/multivariable-calculus/gradient/dot-l.md)

## Proof depends on

- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): closed sublevel sets relative to the domain
- [A set closed in a closed subspace is closed in the whole space](../../../../Topology/topological-spaces/closed-in-closed-subspace-closed.md): closed sublevel sets in the ambient space
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): identify linear functionals with vectors
- [Fenchel–Moreau theorem](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md): biconjugacy for the extension by $+\infty$
- [The linear part is the derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): derivative of the negative linear term
- [Fréchet derivative of a sum](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md): derivative of the tilt
- [Optimality criterion for convex problems](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md): minimization after subtracting a linear functional
- [Subdifferential of a convex function](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md): supporting slopes of the conjugate
- [Fenchel–Young inequality and its equality case](../../../../Economics/general-equilibrium/existence-of-competitive-equilibrium/variational-inequalities-and-walrasian-equilibrium/fenchel-young-inequality-and-its-equality-case.md): identify the points attaining equality for the primal and dual functions
- [Differentiability and singleton subdifferentials](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/differentiability-and-singleton-subdifferentials.md): differentiability and the gradient of the conjugate at a realized slope

## Sources

- S. Bubeck and N. Cesa-Bianchi, [*Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*](https://arxiv.org/pdf/1204.5721v2#page=73), *Foundations and Trends in Machine Learning* 5(1) (2012), 1–122, [doi:10.1561/2200000024](https://doi.org/10.1561/2200000024). Locators refer to arXiv:1204.5721v2: §5.2, Definition 5.2, p. 69, for the conjugate; Definition 5.3, Lemma 5.1 and (5.2), p. 70, for the hypotheses and all three conclusions. The authors refer for a proof to N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (2006), Proposition 11.1 (not read; unverified).
- D. Drusvyatskiy, [*Convex Analysis and Nonsmooth Optimization*](https://sites.math.washington.edu/~ddrusv/crs/Math_516_2020/curr_notes.pdf#page=70), lecture notes of 10 May 2020, §3.5, Theorem 3.37 and Corollary 3.38, pp. 66–67, for the subgradient correspondence, and §3.6, Exercise 3.51, p. 74, for the differentiability criterion.
