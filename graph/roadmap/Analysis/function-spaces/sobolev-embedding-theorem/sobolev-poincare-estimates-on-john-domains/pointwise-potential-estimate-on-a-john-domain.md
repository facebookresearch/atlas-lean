# Pointwise potential estimate on a John domain

Let $n\ge2$, $1<p<n$, and let $\Omega\subset\mathbb R^n$ be a bounded John domain with constant $c_J$. Write $u_\Omega=|\Omega|^{-1}\int_\Omega u$ for the mean of a real $u\in C^\infty(\Omega)\cap W^{1,p}(\Omega)$. For almost every $x\in\Omega$,

$$
|u(x)-u_\Omega|\ \le\ C(n,c_J)\int_\Omega \frac{|\nabla u(y)|}{|x-y|^{n-1}}\,dy.
$$

The nonnegative integral is the order-one Riesz potential of the gradient length extended by zero outside $\Omega$, with no normalization factor. Its value is unaffected by the convention at $y=x$.

## Depends on

- [Bounded John domain](bounded-john-domain.md): the center lies inside the domain and the paths obey the displacement condition.
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the function and its weak first derivatives lie in $L^p$ on the domain.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the hypothesis $u\in C^\infty(\Omega)$ means smoothness to every finite order on the open domain, not smooth extension to its boundary.
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md): subtract the Lebesgue mean on the entire domain.
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): integrate the nonnegative scalar kernel against the length of the gradient.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the assertion permits a Lebesgue-null exceptional set.

## Proof depends on

- [Bounded-overlap chains in a John domain](bounded-overlap-chains-in-a-john-domain.md): the means tend to $u(x)$ by continuity at $x$. Telescope from the base ball through successive intersections; overlap controls the differences of means. For $y\in B_i$, the distance bound gives $|x-y|\le (M+2)r_i$, so $r_i/|B_i|\le C(n,M)|x-y|^{1-n}$ away from the pole. Bounded multiplicity then controls the sum of these nonnegative kernel integrals.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): restriction to each bounded ball gives integrability of the function and gradient at exponent one.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): This exponent-one unit-ball result, rescaled to $B_i$, supplies the mean oscillation bound on p. 142. Theorem 5.25 cited there is stated only for $p>1$; compare the exponent-one bound before (5.52), p. 150.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): averaging the base-ball estimate over the domain bounds the difference between the base-ball and whole-domain means.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): interchange the two nonnegative integrals. The kernel integral over a set of volume $|\Omega|$ is bounded by its integral over a ball of that volume centered at the pole, hence by $C(n)|\Omega|^{1/n}$. The John condition at the center gives $\operatorname{diam}\Omega\le C(n,c_J)|\Omega|^{1/n}$, allowing the resulting constant kernel to be absorbed in $|x-y|^{1-n}$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.4, “Sobolev inequalities on domains”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=145), Department of Mathematics, Aalto University, 2026, §5.4, proof of Theorem 5.33, pp. 142–143, for the chain argument and the pointwise estimate; §5.2, Lemma 5.14, pp. 127–128, for the integrated kernel. The exponent-one ball step uses the separately stated Poincaré–Wirtinger input, not the $p>1$ assertion of Theorem 5.25.
- For the Euclidean volume scaling used in the diameter estimate, see [Euclidean ball volume](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L308 "EuclideanSpace.volume_ball").
