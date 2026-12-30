# Stability of planar Leray–Hopf solutions under changes of data

Let $U\subseteq\mathbb R^2$ be a bounded open set with Lipschitz boundary and let $T,\nu>0$. Write $H$ and $V$ for the closures of smooth compactly supported divergence-free fields in $L^2$ and $H^1_0$, with the $L^2$ and gradient norms, respectively.

For $i=1,2$, let $u_i$ be a no-slip Leray–Hopf solution on $[0,T]$ with viscosity $\nu$, initial velocity in $H$ and force $f_i\in L^2(0,T;V')$. Put $w=u_1-u_2$ and $g=f_1-f_2$. For the weakly continuous representatives and all $0\le s\le t\le T$,

$$
\begin{aligned}
&\|w(t)\|_H^2+\frac{\nu}{2}\int_s^t\|w(r)\|_V^2\,dr\\
&\qquad\le\left(\|w(s)\|_H^2+\frac{2}{\nu}\int_s^t\|g(r)\|_{V'}^2\,dr\right)
\exp\left(\frac{1}{2\nu}\int_s^t\|u_2(r)\|_V^2\,dr\right).
\end{aligned}
$$

## Depends on

- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Leray–Hopf weak solution of the incompressible Navier–Stokes equations](leray-hopf-weak-solution-of-navier-stokes.md)

## Proof depends on

- [The no-slip Navier–Stokes trilinear form in two dimensions](no-slip-trilinear-form.md)
- [Solenoidal Lions–Magenes continuity and energy identity](solenoidal-lions-magenes.md)
- [Generalized Gronwall inequality](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)

## Expansion

The remaining results are square integrability of the convective force in $V'$ and the relative energy identity for two weak velocities with different forces.

## Sources

- [Leray–Hopf weak solutions](leray-hopf-weak-solution-of-navier-stokes.md) and [divergence-free spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md), for the weak equation and norm conventions only. The estimate for differing initial data and forces is derived here.
