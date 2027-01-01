# Eccentric harmonic traces in centered coordinates

Let $D=\{z\in\mathbb C:|z| < 1\}$ and $B=\{z\in\mathbb C:|z-d| < s\}$, where $0\le d < 1$ and $0 < s < 1-d$. For a general center, rotate it to the nonnegative real axis. Put

$$
\ell=\operatorname{arctanh}(d-s),\qquad h=\operatorname{arctanh}(d+s),\qquad
p=\tanh\frac{h+\ell}{2},\qquad q=\tanh\frac{h-\ell}{2}.
$$

Then $p\in B$, $0 < q < 1$, and the automorphism $\varphi(z)=(z-p)/(1-pz)$ of $D$ maps $B$ onto $\{|w| < q\}$ and $\partial B$ onto $\{|w|=q\}$.

For complex $L^2$ data $F$ on $\partial D$, let $TF$ be the trace on $\partial B$ of the Poisson extension to $D$, applied to the real and imaginary parts separately. On each circle use the norm $\|f\|_{\mu}=(\int |f|^2\,d\mu)^{1/2}$ for the indicated measure. For integers $N\ge 0$ write

$$
e_N(T)=\inf_{\operatorname{rank}L\le N}\|T-L\|,
$$

where $L$ ranges over bounded complex linear maps between the same spaces and the norm is the operator norm.

With harmonic measures at $p$ for $D$ and $B$ on the respective circles, $T$ is compact. Its singular values in nonincreasing order, counting multiplicity, and its best errors are

$$
1,\ q,\ q,\ q^2,\ q^2,\ldots,\qquad e_N(T)=q^{\lceil N/2\rceil}.
$$

With arclength normalized to mass one on each circle, $T$ is again compact. Set

$$
b_0=p,\qquad b_1=\frac{|p-d|}{s},\qquad
K=\sqrt{\frac{(1+b_0)(1+b_1)}{(1-b_0)(1-b_1)}}.
$$

In these norms

$$
K^{-1}q^{\lceil N/2\rceil}\le e_N(T)\le K q^{\lceil N/2\rceil},\qquad
\lim_{N\to\infty} e_N(T)^{1/N}=\sqrt q.
$$

The limit specifies the exponential rate, not the individual singular values for arclength.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Harmonic measure](../../../potential-theory/perron-method-and-harmonic-measure/is-harmonic-measure.md) and [Poisson Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md) for singular values as the square roots of the positive eigenvalues of $T^*T$.

## Proof depends on

- [Automorphisms of the open unit disc](../../../complex-analysis/geometric-function-theory/unit-disc-automorphisms.md) and [Images of plane circles and lines under Möbius transformations](../../../complex-analysis/mobius-transformations/mobius-transformations-map-circles-and-lines-to-circles-and-lines.md)
- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md), [Weak maximum principle for harmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md) and [Upper Perron solution](../../../potential-theory/perron-method-and-harmonic-measure/upper-perron-solution.md) for the measure representing continuous boundary data.
- [Harmonic functions composed with holomorphic maps are harmonic](../../../potential-theory/comp-analytic-at.md) for the change of coordinates.
- [Poisson Kernel eq of mem sphere](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md) for the density bounds on each circle.
- [Fourier coefficients of the disk Poisson kernel](../../../harmonic-analysis/fourier-series/summability-kernels/poisson-kernel/fourier-coeff-poisson-kernel-circle.md), [Fourier Hilbert basis on a circle](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/basis.md) and [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Compact diagonal operators on ℓ²](../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md) and [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md) for truncation.
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md) on the first $N+1$ modes.

## Related topics

- [Blaschke factors](../../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md) for $p>0$ and [Extension of a disc automorphism to the closed disc](../../../complex-analysis/geometric-function-theory/injective-holomorphic-maps/extension-of-a-disc-automorphism-to-the-closed-disc.md)
- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md) for existence and [Attainment by truncating a singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/finrank-range-and-op-norm-sub-svd-trunca.md) for the finite-dimensional truncation formula.

## Expansion

Center the inner circle and transport the two harmonic measures together. Separate the constant mode from the positive and negative frequencies. Compare the two boundary norms on each circle before taking the infimum over approximants.

## Sources

The centering, singular values and approximation estimates are derived here. For the disk Poisson formula: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229 (not read; unverified).
