# Godunov's order barrier for linear monotone schemes

Consider an explicit linear scheme $U^{n+1}_j = \sum_{m=-r}^{r} c_m U^n_{j+m}$, $j \in \mathbb{Z}$, with real coefficients independent of $j$ and $n$, for $u_t + a u_x = 0$ with Courant number $\nu = ak/h$ held fixed.

1. **Monotonicity preservation.** The scheme maps every nondecreasing sequence $(U^n_j)_j$ to a nondecreasing sequence if and only if $c_m \ge 0$ for all $m$.
2. **Order barrier.** Suppose the scheme is at least second-order accurate, in the sense that it reproduces the exact solution for quadratic initial data: $\sum_m c_m q(x + mh) = q(x - \nu h)$ for every polynomial $q$ of degree at most $2$, equivalently $\sum_m c_m = 1$, $\sum_m m\, c_m = -\nu$, $\sum_m m^2 c_m = \nu^2$. If it also preserves monotonicity, then $\nu$ is an integer and the scheme is the exact shift $U^{n+1}_j = U^n_{j - \nu}$.

So for a Courant number that is not an integer, a linear monotonicity-preserving scheme is at most first-order accurate, and second-order schemes that do not create oscillations must be nonlinear, as flux- and slope-limited schemes are. For part 1, the step sequence $U_j = 1$ for $j \ge i$ and $0$ otherwise is mapped to a sequence whose increments are the coefficients $c_m$. For part 2, with $c_m \ge 0$ the Cauchy–Schwarz inequality gives $\nu^2 = (\sum_m m c_m)^2 \le (\sum_m c_m)(\sum_m m^2 c_m) = \nu^2$, and equality forces $c$ to be supported at the single index $m = -\nu$.

## Depends on

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Related topics

- [Second-order accuracy and stability of the Lax–Wendroff scheme](lax-wendroff-scheme-for-linear-advection.md): second order and not monotone.
- [Accuracy, stability and monotonicity of the Lax–Friedrichs scheme](lax-friedrichs-scheme-for-linear-advection.md): monotone and first order.
- [Upwind scheme](../upwind-scheme/README.md)

## Sources

- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 19, "Nonlinear Stability": the hierarchy monotone, $L^1$-contracting, TVD, monotonicity preserving, and "Theorem (Godunov): A linear, monotonicity preserving method is at most first order accurate", followed by flux and slope limiters. The slide states the theorem informally; the precise form above, with order expressed by the three moment conditions, and its proof are derived here. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec19/>
