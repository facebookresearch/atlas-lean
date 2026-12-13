# Null-homology of the unit circle depends on the ambient open set

Every cycle in the complex plane is homologous to zero in the plane. In particular, the unit circle traversed once counterclockwise is homologous to zero in $\mathbb C$, but the same circle is not homologous to zero in $\mathbb C\setminus\{0\}$.

Here a cycle in an open set $U$ is a chain equivalent to a finite integer combination of closed piecewise $C^1$ paths in $U$. It is homologous to zero in $U$ when its winding number is zero at every point outside $U$. This is not the same as being equivalent to the zero chain: equivalence to zero requires the integral of every continuous complex-valued test function on $U$ to vanish.

## Depends on

- [Is Piecewise C1 circle Path](../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md): the positively oriented unit circle is a single closed smooth path, hence is a cycle in either open set.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): for $a$ outside the cycle, its winding number is $(2\pi i)^{-1}\int_\Gamma dz/(z-a)$, summing with the chain’s integer coefficients.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the integral test for chain equivalence allows continuous functions, not just holomorphic functions.

## Proof depends on

- [Curve Integral circle Path](../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md): there are no exterior points to test for $U=\mathbb C$. For the punctured plane there is exactly one: at $0$ the integral on $z=e^{it}$ is $\int_0^{2\pi} i\,dt=2\pi i$, giving winding number $1$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the circle parametrization has velocity $ie^{it}$. As an independent check of the distinction, the globally continuous test $z\mapsto\bar z$ agrees with $1/z$ on this circle, so its integral is also $2\pi i$, not zero.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=96), v1.10 (November 5, 2026), §4.2, Definition 4.2.1 and the paragraph following it, printed p. 96 (ambient-set comparison and distinction from chain equivalence); [§4.1.2, Definition 4.1.1 and the unit-circle calculation, p. 94](https://www.jirka.org/ca/ca.pdf#page=94). For the continuous-test convention see [§3.1, Definition 3.1.9, pp. 58–59](https://www.jirka.org/ca/ca.pdf#page=58) and for cycles §3.2, Definition 3.2.5.
