# Gaussian barrier on the annulus between radii one-half and one

Let $A=\{x\in\mathbb R^n:1/2<|x|<1\}$. For $k>0$ put

$$
z(x)=e^{-k|x|^2}-e^{-k}.
$$

On $A$ one has $0<z(x)<1$. On the outer sphere $z$ vanishes, and its derivative in the outward unit normal direction is negative.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/species-interactions-and-chemostats/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): restricted to the real axis.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

Attach strict monotonicity and positivity of the real exponential, and the coordinate differentiation of the squared radius used in Step 2 of Wheeler’s proof of Lemma 3.7.

## Sources

- Miles Wheeler, [*MA40203: Theory of Partial Differential Equations*, §3.3, Lemma 3.7](https://www.mileshwheeler.com/ma40203/sec-strong.html#lem-ballhopf), University of Bath, 9 May 2025 edition. The opening of the proof specifies the Gaussian, its bounds and the annulus; Steps 2 and 3 compute the derivatives and evaluate the outward derivative at the unit sphere.

## Related topics

- [Hopf's boundary-point lemma](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)
