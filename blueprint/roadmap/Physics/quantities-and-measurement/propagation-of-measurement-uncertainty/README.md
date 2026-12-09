# Propagation of measurement uncertainty

A measurement function $f$ maps input quantities to a reported quantity. Fix numerical units for each input and the output. Let $X=(X_1,\ldots,X_n)$ be a random input vector with finite second moments, let $x$ be the input estimate, and let $f$ be differentiable at $x$. Write $c_i=\partial_i f(x)$ and $\Sigma_{ij}=\operatorname{Cov}(X_i,X_j)$. The first-order model replaces $f(X)$ by the affine quantity $L=f(x)+\sum_i c_i(X_i-x_i)$.

The [first-order law of propagation](measurement-function-linearized-variance.md), an instance of the [affine variance identity](measurement-function-variance-affine-com.md), gives exactly

$$
\operatorname{Var}(L)=\sum_{i=1}^n\sum_{j=1}^n c_i c_j\Sigma_{ij}.
$$

Each summand has squared output units: $c_i$ has output units per unit of input $i$. If the inputs are uncorrelated, only diagonal terms remain ([uncorrelated case](measurement-function-linearized-variance-3.md)). For nonlinear $f$ the displayed equation does **not in general** give $\operatorname{Var}(f(X))$. At a point where all sensitivities vanish it predicts zero linearized variance, even though the output can vary. For example, $f(z)=z^2$ at $x=0$ has zero slope; an input taking $-1,0,1$ with probabilities $1/4,1/2,1/4$ has mean zero and gives output variance $1/4$ in squared output units.

[JCGM 100:2008](https://www.bipm.org/documents/20126/2071204/JCGM_100_2008_E.pdf), §§5.1.2 and 5.2.2, Eqs. (10) and (13), use **estimated** variances and covariances for the combined standard uncertainty. Those inputs are evidence about dispersion; they are not prerequisites for the population identity. When the nonlinearity of $f$ is significant, the Note to §5.1.2 requires higher-order Taylor terms and lists the next-order terms for normally distributed inputs; it gives no general error bound. In the example above, with $u^2=\operatorname{Var}(X)=1/2$, that term is $2u^4=1/2$, the exact output variance for a normal input, while the three-point input gives $1/4$. The [Taylor remainder bound](measurement-function-first-order-remaind-2.md) instead requires a bounded second derivative on a specified box and bounds the pointwise output error, not a variance.

## Variance of linear and affine combinations

- [Variance of a linear combination of inputs](measurement-function-variance-linear-com.md)
- [Variance of an affine combination of inputs](measurement-function-variance-affine-com.md)

## First-order law of propagation and its remainder

- [First-order law of propagation of uncertainty, correlated inputs](measurement-function-linearized-variance.md)
- [First-order law of propagation for a C¹ measurement function](measurement-function-linearized-variance-2.md)
- [First-order law of propagation, uncorrelated inputs](measurement-function-linearized-variance-3.md)
- [Explicit remainder of the first-order linearization](measurement-function-first-order-remaind.md)
- [Explicit first-order remainder for a C² measurement function](measurement-function-first-order-remaind-2.md)

## Relative uncertainty of power laws

- [Power-law measurement function](power-law.md)
- [A power law with nonzero inputs is nonzero](power-law-ne-zero.md)
- [Derivative of a power law](has-fderiv-at-power-law.md)
- [Sensitivity coefficients of a power law](fderiv-power-law-single.md)
- [Derivative of the logarithm of a power law](has-fderiv-at-log-power-law.md)
- [First-order relative uncertainty of products, quotients and powers](relative-uncertainty-power-law-first-ord.md)
- [First-order variance of the logarithm of a power law](linearized-variance-log-power-law-first.md)

## Significant figures as a reporting function

- [Decimal shift for k significant figures](sig-fig-shift.md)
- [Rounding to k significant figures](round-sig-fig.md)
- [The decimal exponent between consecutive powers of ten](floor-logb-ten-abs-eq.md)
- [Rounding place from the decimal exponent](round-sig-fig-eq-of-zpow-le-of-lt.md)
- [Rounding to significant figures is well defined](round-sig-fig-well-defined.md)
- [Zero rounds to zero](round-sig-fig-zero.md)
- [Rounding error is at most half a unit in the last place](abs-round-sig-fig-sub-le.md)
- [Rounding is not an uncertainty calculus](exists-round-sig-fig-add-ne.md)
