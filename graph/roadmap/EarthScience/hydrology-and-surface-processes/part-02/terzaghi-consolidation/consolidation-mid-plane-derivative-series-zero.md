# Zero mid-plane flux forces vanishing even sine coefficients

Let $H > 0$ be the drainage path, $c_v > 0$ the consolidation coefficient, and
$f \in L^2((0, 2H), dz)$ real-valued. Let $u$ be the
[classical double-drainage solution](classical-consolidation-boundaries.md) on
$(0, 2H)$ with initial trace $f$ and sine coefficients
$a_n(f) = \int_0^{2H} f(z) H^{-1/2} \sin(n \pi z / (2H))\,dz$.

Then $u_z(t, H) = 0$ for every $t > 0$ if and only if $a_{2k}(f) = 0$ for every
integer $k \ge 1$.

At $z = H$, odd modes satisfy $\cos(n\pi/2) = 0$ and drop out of the termwise
derivative series, leaving

$$
u_z(t, H) = \sum_{k=1}^\infty (-1)^k \frac{k\pi}{H^{3/2}}
  a_{2k}(f) \exp\bigl(-c_v (k\pi/H)^2 t\bigr).
$$

Because the decay rates $\lambda_k = c_v (k\pi/H)^2$ are strictly increasing,
multiplying by $e^{\lambda_{k_0} t}$ and letting $t \to \infty$ forces
$a_{2k_0}(f) = 0$ inductively for every $k_0 \ge 1$.

## Depends on

- [Classical consolidation with one or two drained faces](classical-consolidation-boundaries.md): the termwise-differentiated spectral series.
- [Spectral solution and initial trace for consolidation](spectral-consolidation-solution.md): the full-layer sine coefficients.

## Proof depends on

- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): large-time limit of the rescaled tail series.

## Sources

- Derived here from the double-drainage spectral series in [Verruijt, *Soil Mechanics*](https://geo.verruijt.net/software/SoilMechBook2012.pdf#page=102), §16.1, (16.1)–(16.4), p. 102.
