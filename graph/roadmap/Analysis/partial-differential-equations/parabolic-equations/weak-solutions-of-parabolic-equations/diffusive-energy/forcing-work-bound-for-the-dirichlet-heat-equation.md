# Estimate of the forcing work in the Dirichlet heat energy balance

Let $T>0$ and let $\Omega\subset\mathbb R^n$ be bounded and open, with $C^1$ boundary for classical integration by parts. Let $u$ be a smooth real solution up to the boundary of

$$
 u_t=\Delta_xu+f\quad\text{in }\Omega\times(0,T),\qquad
 u=0\quad\text{on }\partial\Omega\times(0,T],\qquad u(\cdot,0)=g.
$$

Set $M=\max_{0\le s\le T}\int_\Omega u(x,s)^2\,dx$. For $0\le t\le T$ and every $\varepsilon>0$,

$$
 \int_0^t\!\int_\Omega f(x,s)u(x,s)\,dx\,ds
 \le \frac{1}{4\varepsilon}\int_0^T\!\int_\Omega |f(x,s)|^2\,dx\,ds
       +\varepsilon T M.
$$

## Depends on

- [Space-time cylinder](../cylinder.md)
- [Domain with $C^1$ boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator in Euclidean space](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Least upper bound of a subset](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Twice a product is at most the sum of the squares](../../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/order-compatibility-for-semirings/twice-a-product-and-the-sum-of-squares.md): with $a/(2\sqrt\varepsilon)$ and $\sqrt\varepsilon\,b$ in place of $a$ and $b$ it gives $ab\le a^2/(4\varepsilon)+\varepsilon b^2$ for real $a,b$ and $\varepsilon>0$.
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Expansion

- **Source check.** Find a located source for the stated bound on the
  forcing work, with the constants $1/(4\varepsilon)$ and $\varepsilon T M$.
  The candidate is the estimate after (6.3) in Hunter's notes, §6.1, p. 178,
  cited below.

## Sources

- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis, revised June 18, 2014, §6.1, Dirichlet problem (6.2), p. 177; the three-line estimate of the forcing integral between (6.3) and (6.4), p. 178. (not read; unverified)
