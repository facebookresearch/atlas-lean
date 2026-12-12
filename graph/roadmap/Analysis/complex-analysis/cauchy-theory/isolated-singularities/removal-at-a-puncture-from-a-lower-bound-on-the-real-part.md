# Removal at a puncture from a lower bound on the real part

Let $p\in\mathbb C$ and $r>0$. Suppose $f$ is holomorphic on $0<|z-p|<r$ and $\operatorname{Re}f(z)\ge M$ there for some real $M$. Then $f$ extends to a holomorphic function on the whole disc $|z-p|<r$. There is no assumption that $|f|$ is bounded near $p$.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the extension must be holomorphic at the center and agree with $f$ on the punctured disc.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the disc has positive radius in the Euclidean metric on the plane.

## Proof depends on

- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](riemann-removable-singularity.md): apply the theorem not to $f$ but to $h=1/(1+f-M)$. The denominator has real part at least one, so it never vanishes and $|h|\le1$. Let $H$ denote the holomorphic extension of $h$ across $p$. On the punctured disc we have $\operatorname{Re}H=(1+\operatorname{Re}f-M)/|1+f-M|^2>0$.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md) and [Complex differentiability implies the Cauchy–Riemann equations](../cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md): write $H=u+iv$. The local Taylor series give smoothness. From $u_x=v_y$ and $u_y=-v_x$ the equality of mixed partials gives $u_{xx}+u_{yy}=0$. Thus $u$ is harmonic on the full disc, including $p$.
- [Mean-value property of harmonic functions, and its converse](../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): $u(p)$ is the average of $u$ over a smaller closed disc centered at $p$. The function $u$ is nonnegative there by continuity and strictly positive off $p$, so its average is positive. In particular $H(p)\ne0$. As $H$ also never vanishes off $p$, the function $M-1+1/H$ is holomorphic throughout the disc and agrees with $f$ away from $p$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=185), v1.10 (November 5, 2026), §7.3. Removal under a lower bound on the real part is posed as an exercise in Exercise 7.3.1, printed p. 185, which asks for a proof using harmonic functions. The bounded reciprocal and harmonic mean-value argument above verify the exercise.
