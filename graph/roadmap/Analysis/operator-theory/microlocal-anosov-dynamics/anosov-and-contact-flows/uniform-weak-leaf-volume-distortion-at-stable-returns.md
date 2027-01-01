# Uniform weak-leaf volume distortion at stable returns

Let $\varphi_t$ be a smooth Anosov flow on a closed connected smooth
Riemannian manifold $M$. Set $f=\varphi_1$. Write $F=E_0\oplus E_u$ for
the tangent bundle of the weak unstable foliation, including the flow
direction $E_0$. For $t\in\mathbb R$ put

$$
J_t(x)=\left|\det\bigl(D\varphi_t(x):F(x)\to F(\varphi_t x)\bigr)\right|,
$$

where the determinant uses the induced Riemannian volumes. Write
$d_s$ and $d_{wu}$ for intrinsic distance within a strong stable leaf
and a weak unstable leaf, respectively.

There are $r>0$ and $D\ge 1$ such that for every integer $n\ge 0$ and
every pair $x,y\in M$,

$$
D^{-1}\le \frac{J_n(x)}{J_n(y)}\le D
$$

in either of these two cases:

- $x,y$ lie on one strong stable leaf and $d_s(x,y) < r$.
- $f^n x,f^n y$ lie on one weak unstable leaf and $d_{wu}(f^n x,f^n y) < r$.

The first case includes pairs $x,h(x)$ in a sufficiently small product
box, where $h$ sends $x$ on one weak unstable plaque along its local
strong stable leaf to a second weak unstable plaque.
The second compares preimages of points in the same intrinsic weak
unstable ball of radius $r/2$ at time $n$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Strong and weak foliations of an Anosov flow](strong-and-weak-foliations-of-an-anosov-flow.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Convergence of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

Establish Hölder continuity of the one-step log Jacobian and bound its
sums along strong leaves. Separate a bounded flow shift from the
contracting direction in the terminal weak unstable ball.

## Sources

The two distortion bounds are derived here.
