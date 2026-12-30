# Bounds and outward derivative of the Gaussian barrier on an annulus

Let $n$ be a positive integer, $k>0$ a real number and $B$ the open unit ball about the origin in $\mathbb R^n$. Write $A=\{x\in B:1/2<|x|<1\}$ and define

$$
z(x)=e^{-k|x|^2}-e^{-k}\qquad (x\in\mathbb R^n).
$$

For every $x\in A$ one has $0<z(x)<1$. At every point $p$ of the outer sphere $|p|=1$, the outward unit normal is $\nu(p)=p$ and

$$
z(p)=0,\qquad \partial_\nu z(p)=-2ke^{-k}<0.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [The derivative along an affine line](../../calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/directional-derivatives/the-derivative-along-an-affine-line.md): the direction is the outward normal at $p$.

## Proof depends on

- `Real.exp_strictMono` for the two comparisons of exponents, `Real.exp_zero` for the upper bound and `Real.exp_pos` for the signs.
- [Strict derivative of the squared norm](../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): the derivative of $|x|^2$ sends $h$ to $2\langle x,h\rangle$. Use `HasStrictFDerivAt.hasFDerivAt` to pass to the Fréchet derivative.
- [Fréchet derivative under a constant scalar action](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md): multiply the squared radius by $-k$.
- [Fréchet derivative of a composition](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): `HasFDerivAt.exp` specializes the chain rule to the real exponential. Subtracting $e^{-k}$ uses `HasFDerivAt.sub_const`.
- [Partial derivative on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md): evaluate the derivative of the squared radius on the $j$th coordinate vector to obtain $2x_j$.
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the defining function $|x|^2-1$ has gradient $2p$ at the outer sphere. Normalizing gives the outward direction.
- `HasFDerivAt.hasLineDerivAt` evaluates the derivative along $p$; `real_inner_self_eq_norm_sq` gives $\langle p,p\rangle=1$.

## Sources

- Miles Wheeler, [*MA40203: Theory of Partial Differential Equations*, §3.3, proof of Lemma 3.7](https://www.mileshwheeler.com/ma40203/sec-strong.html#lem-ballhopf), University of Bath, [9 May 2025 edition](https://www.mileshwheeler.com/ma40203/frontmatter.html). The opening specifies the barrier, its bounds and the annulus. Step 2 gives the coordinate derivatives and Step 3 evaluates the normal derivative.
- Mathlib, [`Real.exp_strictMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L295-L298), [`Real.exp_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L205), [`Real.exp_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L279-L282).
- Mathlib, [`HasStrictFDerivAt.hasFDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Basic.lean#L322-L325), [`HasFDerivAt.exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L353-L355), [`HasFDerivAt.sub_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Add.lean#L714-L718).
- Mathlib, [`HasFDerivAt.hasLineDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/Basic.lean#L275-L278) and [`real_inner_self_eq_norm_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L397-L398).

## Related topics

- [Hopf's boundary-point lemma](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)
