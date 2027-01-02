# Global existence in Sobolev spaces for linear symmetric hyperbolic systems

For smooth bounded coefficients, the Cauchy problem for a linear Friedrichs symmetric hyperbolic system on $\mathbb{R}^n \times [0, T]$ has a unique global solution in $C([0, T]; H^s(\mathbb{R}^n))$ for every integer Sobolev order $s \ge 0$.

Let $\partial_t u + \sum_{j=1}^n A^j(x, t) \partial_{x_j} u + B(x, t) u = f$ be a symmetric hyperbolic system on $\mathbb{R}^n \times [0, T]$ whose coefficient matrices $A^j, B$ are smooth with all spatial and temporal derivatives bounded on $\mathbb{R}^n \times [0, T]$. For every integer $s \ge 0$, every $g \in H^s(\mathbb{R}^n; \mathbb{R}^m)$, and every $f \in L^2(0, T; H^s(\mathbb{R}^n; \mathbb{R}^m))$, there exists a unique solution $u \in C([0, T]; H^s(\mathbb{R}^n; \mathbb{R}^m))$ with $u(\cdot, 0) = g$, satisfying

$$
\max_{0 \le t \le T} \|u(t)\|_{H^s(\mathbb{R}^n)} \le C(s, T, A^j, B) \bigl( \|g\|_{H^s(\mathbb{R}^n)} + \|f\|_{L^2(0, T; H^s(\mathbb{R}^n))} \bigr).
$$

If furthermore $s > n / 2 + 1$ and $f \in C([0, T]; H^{s-1}(\mathbb{R}^n; \mathbb{R}^m))$, then $\partial_t u \in C([0, T]; H^{s-1}(\mathbb{R}^n; \mathbb{R}^m))$ and there is a unique classical $C^1(\mathbb{R}^n \times [0, T])$ solution.

## Depends on

- [Friedrichs symmetric hyperbolic first-order system](symmetric-hyperbolic-first-order-system.md): $n,m\ge1$, $T>0$, identity time coefficient and symmetric $A^j$.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^s=W^{s,2}$ componentwise.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the forcing is square-integrable in time with values in $H^s$.
- [Continuous maps](../../../../Topology/topological-spaces/continuous-map.md): continuity on the closed time interval in the indicated Sobolev norm.
- [Action of a differential operator on distributions](../../../distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md): the equation on $\mathbb R^n\times(0,T)$, including at order $s=0$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Completeness of Sobolev spaces](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the Hilbert space structure of $H^s$.
- [Standard Friedrichs mollifier](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Derivatives of a distribution convolved with a test function](../../../distributions/convolution-regularization/smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Comparison of $L^p$ seminorms](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): the $L^1$ time bound for the $H^s$-valued forcing.
- [Almost-everywhere derivative of a Banach-valued interval integral](../../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md): the $H^s$ derivative of $t\mapsto\int_0^t f(\tau)\,d\tau$ for almost every $t$.
- [Global Picard–Lindelöf theorem in Banach spaces](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md): existence and uniqueness for continuous fields uniformly Lipschitz in the state.
- [L² energy estimate and uniqueness for symmetric hyperbolic systems](energy-estimate-for-symmetric-hyperbolic-systems.md): the estimate for regular solutions.
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): continuous $H^{s-1}$ right-hand side.
- [Embedding of Fourier Sobolev spaces into classical functions](../../../function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md): orders $s$ and $s-1$ for the classical solution.

## Expansion

- Friedrichs' uniform $L^2$ commutator estimate for $A^j\partial_{x_j}$ and spatial mollification.
- Well-posedness of the regularized Banach-space equation with square-integrable forcing.
- Sobolev stability of symmetric systems with adjoint smoothing, uniform in the smoothing scale.
- A two-scale error bound for regularized symmetric hyperbolic systems.
- Strong convergence in $C([0,T];H^s)$ and the distributional equation and initial trace of the limit.
- Uniqueness in $C([0,T];L^2)$.
- Continuity of the $H^{s-1}$ time derivative under the additional forcing hypothesis.
- Equivalence of the integer weak-derivative and Fourier Sobolev norms.
- Joint $C^1$ regularity up to the time endpoints and classical uniqueness without a decay assumption.

## Sources

- [K. O. Friedrichs, Symmetric hyperbolic linear differential equations, *Comm. Pure Appl. Math.* 7 (1954), 345–392](https://doi.org/10.1002/cpa.3160070206), Sections 4–6, pp. 358–375 (not read; unverified).
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.3.2 ($L^2$/$H^1$ existence via vanishing viscosity), pp. 424–429 (not read; unverified).
