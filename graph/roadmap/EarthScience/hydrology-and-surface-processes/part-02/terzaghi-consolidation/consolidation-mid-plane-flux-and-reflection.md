# Impermeable mid-plane and half-layer reflection in a doubly drained layer

Let $H > 0$ be the drainage path and $c_v > 0$ the consolidation coefficient. For real
$f \in L^2((0, 2H), dz)$, let $u$ solve $u_t = c_v u_{zz}$ on $(0, 2H)$ with
$u(t, 0) = u(t, 2H) = 0$ and initial excess pore pressure $f$. Let $v$ solve the same
equation on $(0, H)$ with $v(t, 0) = 0$, $v_z(t, H) = 0$ and initial pressure
$f|_{(0, H)}$. Both are
[classical solutions with an $L^2$ initial trace](classical-consolidation-boundaries.md).

The following conditions are equivalent:

- $f(z) = f(2H - z)$ for almost every $z \in (0, 2H)$.
- The mid-plane has zero flux: $u_z(t, H) = 0$ for every $t > 0$.
- The half-layer solution recovers the whole profile:
  $u(t, z) = v(t, \min\{z, 2H - z\})$ for every $t > 0$ and $0 \le z \le 2H$.

## Depends on

- [Classical consolidation with one or two drained faces](classical-consolidation-boundaries.md): the two boundary problems and solution class.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): almost-everywhere symmetry of the initial pressure.

## Proof depends on

- [Symmetry of initial pore pressure and vanishing even sine coefficients](consolidation-even-sine-coefficients-symmetry.md)
- [Zero mid-plane flux forces vanishing even sine coefficients](consolidation-mid-plane-derivative-series-zero.md)
- [Spectral solution and initial trace for consolidation](spectral-consolidation-solution.md): matching odd double-drainage modes with single-drainage modes.

## Sources

- Arnold Verruijt, [*Soil Mechanics*](https://geo.verruijt.net/software/SoilMechBook2012.pdf#page=102), Delft University of Technology, 2012 screen version, §16.1, (16.1)–(16.4) and the discussion of Figure 16.1, p. 102, for the half-layer convention under uniform loading. The equivalence for general $L^2$ data is derived here.
