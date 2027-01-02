# The no-slip Navier–Stokes trilinear form in two dimensions

Let $U\subseteq\mathbb R^2$ be a bounded open set with Lipschitz boundary. Let $H$ and $V$ be the closures of smooth compactly supported divergence-free fields in $L^2$ and $H^1_0$, respectively. Use $\|u\|_H=\|u\|_2$ and $\|u\|_V=\|\nabla u\|_2$, with the Frobenius norm on gradients.

For $u,v,w\in V$, the trilinear form

$$
b(u,v,w)=\int_U ((u\cdot\nabla)v)\cdot w\,dx
$$

is well defined and satisfies $b(u,v,w)=-b(u,w,v)$, in particular $b(u,v,v)=0$. Its bound is

$$
|b(u,v,w)|\le \frac{1}{\sqrt 2}
\bigl(\|u\|_H\|u\|_V\|w\|_H\|w\|_V\bigr)^{1/2}\|v\|_V.
$$

The quadratic convection operator $B:V\to V'$ defined by $\langle B(u),v\rangle=b(u,u,v)$ satisfies

$$
\|B(u)\|_{V'}\le \frac{1}{\sqrt 2}\|u\|_H\|u\|_V.
$$

## Depends on

- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Leray–Hopf weak solution of the incompressible Navier–Stokes equations](leray-hopf-weak-solution-of-navier-stokes.md)

## Proof depends on

- [Planar Ladyzhenskaya inequality for zero-trace fields](planar-ladyzhenskaya.md)
- [Moving a line derivative across a bilinear pairing](../../../../calculus-in-normed-spaces/integration-by-parts-for-directional-derivatives/moving-a-line-derivative-across-a-bilinear-pairi.md)
- [Hölder's inequality for nonnegative functions](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Expansion

The remaining results are skew symmetry on divergence-free test fields and continuity of the trilinear integral in the $H^1_0$ topology.

## Sources

- [Divergence-free spaces](divergence-free-sobolev-spaces-and-helmholtz-projection.md) and [Leray–Hopf weak solutions](leray-hopf-weak-solution-of-navier-stokes.md), for the spaces, norms and convention for $b$ only.
- A. Azouani, E. Olson and E. S. Titi, *Continuous Data Assimilation Using General Interpolant Observables*, arXiv:1304.0997v1 (2013), §2, p. 7, for the no-slip closure and dual pairing conventions on connected $C^2$ domains only. The estimates with the displayed constant and skew symmetry on Lipschitz open sets are derived here.
