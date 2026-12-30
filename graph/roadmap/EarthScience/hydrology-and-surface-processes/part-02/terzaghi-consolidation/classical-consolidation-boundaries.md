# Classical consolidation with one or two drained faces

Let $c_v>0$ be the consolidation coefficient and $H_{\mathrm{dr}}>0$ the drainage path.
Measure depth $z$ from a drained face. The layer thickness $L$ and boundary conditions
at each time $t>0$ are as follows:

- Double drainage: $L=2H_{\mathrm{dr}}$, with $u(t,0)=u(t,L)=0$.
- Single drainage: $L=H_{\mathrm{dr}}$, with $u(t,0)=0$ and $u_z(t,L)=0$ (left derivative).

In either case, for every real initial excess pore pressure $f\in X=L^2((0,L),dz)$,
there is exactly one classical solution of Terzaghi's equation

$$
u_t(t,z)=c_vu_{zz}(t,z),\qquad t>0,\quad 0<z<L,
$$

with the stated boundary conditions and initial trace $f$. Here a classical solution is
continuous on $(0,\infty)\times[0,L]$, with continuous $u_t,u_z,u_{zz}$ in the interior.
Its spatial slices extend to a continuous map $[0,\infty)\to X$ with value $f$ at zero.
There is no pointwise boundary condition on $f$.

For $t>0$ and $0\le z\le L$ the solution is the pointwise sum of the
[spectral series](spectral-consolidation-solution.md):

$$
u(t,z)=\sum_{n=1}^\infty e^{-c_vq_n^2t}a_n(f)e_n(z).
$$

Here $e_n(z)=\sqrt{2/L}\sin(q_nz)$, $a_n(f)=\int_0^L f(y)e_n(y)\,dy$ and
$q_n=n\pi/L$ for double drainage or $(n-\tfrac12)\pi/L$ for single drainage.
The solution is smooth up to both faces at positive times. For every $\delta>0$,
the series and its termwise derivatives of all orders in time and depth converge
normally on $[\delta,\infty)\times[0,L]$ (the supremum norms of their terms are
summable). Their uniform limits are the corresponding values and derivatives of $u$.

## Depends on

- [Spectral solution and initial trace for consolidation](spectral-consolidation-solution.md): the normalized series and its $L^2$ interpretation.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the initial data.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): positive-time regularity at the faces.
- [Normal convergence](../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/converges-normally-on.md): summability of uniform bounds on the terms.

## Proof depends on

- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bounds on the initial coefficients.
- [Root test](../../../../Analysis/sequences-and-series/convergence/convergence-tests/root-test/summable-norm-of-root-test-tendsto-lt-on.md): summability of the derivative bounds.
- [Weierstrass M-test](../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md) and [continuity of uniform limits](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): convergence and continuity on positive-time strips.
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): termwise differentiation in each variable.
- [Uniform polynomial approximation](../../../../Analysis/approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md): density of finite mode sums in continuous profiles vanishing at the drained faces.
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md): comparison on time strips for uniqueness.

## Expansion

Separate uniform bounds for the differentiated series, uniform approximation by compatible modes and comparison with an impermeable face.

## Sources

- Arnold Verruijt, [*Soil Mechanics*](https://geo.verruijt.net/software/SoilMechBook2012.pdf#page=102), Delft University of Technology, 2012 screen version, §§16.1–16.2, (16.1)–(16.4) and (16.11), pp. 102–103, for the equation, face conditions and mode convention for uniform initial pressure, with height measured from the impermeable face. The classical result for arbitrary $L^2$ data is derived here.

## Related topics

- [Sine series for a bar with cold ends](../../../../Physics/thermodynamics-and-heat-transfer/transient-conduction-in-a-finite-bar/sine-series-for-a-bar-with-cold-ends.md): the two-Dirichlet-boundary temperature problem.
