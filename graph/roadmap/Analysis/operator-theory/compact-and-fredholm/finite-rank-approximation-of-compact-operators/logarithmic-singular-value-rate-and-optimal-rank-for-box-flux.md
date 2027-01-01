# Logarithmic singular value rate and optimal rank for box flux

Let $a,b,c>0$, $D=(0,a)\times(0,b)$ and $H=L^2(D;\mathbb R)$ with Lebesgue measure. For a finite real sum of double-sine modes on the top face of $D\times(0,c)$, let $u$ be the harmonic function continuous on the closed box with those top values and zero on the other five faces. Let $T:H\to H$ be the bounded extension of the map taking the top values to the inward derivative $\partial_z u$ at $z=0$, with both faces identified with $D$. No classical boundary data for general $L^2$ inputs are required.

List the horizontal wavenumbers

$$
k_{mn}=\pi\sqrt{m^2/a^2+n^2/b^2},\qquad m,n\in\{1,2,\ldots\},
$$

in nondecreasing order as $k_1,k_2,\ldots$, counting each pair separately. Write $s_1\ge s_2\ge\cdots>0$ for the singular values of $T$ with multiplicity.

For every integer $N\ge 0$, the best operator-norm error among bounded linear maps $S:H\to H$ of rank at most $N$ is

$$
\min_{\operatorname{rank}S\le N}\|T-S\|=s_{N+1}=\frac{k_{N+1}}{\sinh(c k_{N+1})}.
$$

One optimizer is the map that agrees with $T$ on the first $N$ double-sine modes and vanishes on their orthogonal complement. The modes are the products $\sin(\pi mx/a)\sin(\pi ny/b)$. Any order within a tie is allowed, even when the cutoff splits the tie. For $N=0$ the error is $\|T\|=s_1$.

For fixed $a,b,c$ the natural logarithms satisfy

$$
\log s_j=-2c\sqrt{\frac{\pi j}{ab}}+\tfrac12\log j+O(1)
\qquad(j\to\infty),
$$

where the remainder is bounded independently of $j$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) and [Sine basis functions on $[0, 1]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md) for the face data.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) and [Singular value expansion of a compact operator](../ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md). Rank means the dimension of the range.
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md).

## Proof depends on

- [Spectrum of the harmonic transfer between opposite box faces](spectrum-of-the-harmonic-transfer-between-opposite-box-faces.md) for the positive diagonal extension and its singular values.
- [Derivative of the real hyperbolic sine](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-sine.md) and [Derivative of the real hyperbolic cosine](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-cosine.md) for strict ordering by wavenumber.
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md) for the error of truncation.
- [Eckart–Young theorem in operator norm](../../eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md) on the span of the first $N+1$ modes, or [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md) on that span.
- [Area of an open disk in the complex plane](../../../../MeasureTheory/lebesgue-measure/area-of-an-open-disk-in-the-complex-plane.md) for the quarter-disk count in frequency coordinates.

## Related topics

- [Compact operators are norm limits of finite-rank operators](exists-tendsto-finite-rank-approx.md) gives existence of approximations without specifying the optimal error at each rank.

## Expansion

Compare the number of wavenumbers at most $K$ with $abK^2/(4\pi)$ using grid cells of sides $\pi/a$ and $\pi/b$. Keep the inner comparison radius nonnegative. Control the counts strictly below and at a repeated wavenumber before inverting the estimate. Separate the logarithmic contribution of the numerator from the decay of the hyperbolic denominator.

## Sources

The box-specific minimum and its logarithmic rate are derived here. For the general truncation formula for compact Hilbert-space operators: N. R. Franco, *Measurability and continuity of parametric low-rank approximation in Hilbert spaces: linear operators and random variables*, Revista Matemática Complutense 39, 555–596, §2.1.1, Lemma 2.1, (4) (not read; unverified).
