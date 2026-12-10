# Radial harmonic function between two concentric spheres

Fix $n\ge 3$ and $R>0$. On the Euclidean annulus $R/2<|x|<R$ in $\mathbb R^n$, the harmonic function with continuous boundary values $1$ on the inner sphere and $0$ on the outer sphere is

$$
h(x)=\frac{(R/|x|)^{n-2}-1}{2^{n-2}-1}.
$$

At each $x$ on the outer sphere, with outward unit normal $\nu=x/R$, its normal derivative is

$$
\partial_\nu h(x)=-\frac{n-2}{(2^{n-2}-1)R}.
$$

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Mean-value property of harmonic functions, and its converse](harmonic-on-nhd-iff-forall-average-close.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [The Newtonian kernel is harmonic away from the origin](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Linear combinations of harmonic functions are harmonic](../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md)
- [Uniqueness for the Dirichlet problem for Poisson's equation](eq-on-closure-of-neg-laplacian-eq.md)
- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): the derivative with exponent $2-n$ at the positive radius $R$.
- [Derivative of the norm in a real space applied to a vector](../../hilbert-spaces/derivatives-of-the-norm/fderiv-norm-apply-real.md): the radius has derivative one in the outward unit normal direction.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, revised June 18, 2014, §2.3.2, proof of Lemma 2.21, printed p. 30, first two displays (harmonic profile for $n\ge3$ and its outer normal derivative).

## Related topics

- [Hopf's boundary-point lemma](../../partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)
