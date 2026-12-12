# Lighthill-Blake squirmer swimming-speed theorem

A spherical squirmer of radius $a$ driven by tangential surface slip in Stokes flow swims at $U=2B_1/3$, set by the first slip mode alone; the second mode carries the stresslet, and for $B_1>0$ its sign decides pusher versus puller.

Let $a>0$ and let a rigid sphere of radius $a$ move with velocity $U\mathbf{e}_z$ through an unbounded incompressible Newtonian Stokes fluid at rest at infinity. In body-fixed spherical coordinates $(r,\theta)$, $\theta$ measured from $\mathbf{e}_z$, the fluid velocity on $r=a$ relative to the sphere is purely tangential and axisymmetric,

$$
u_\theta(a,\theta)=\sum_{n\ge1}B_nV_n(\cos\theta),\qquad V_n(x)=\frac{2\sqrt{1-x^2}}{n(n+1)}P_n'(x),
$$

with real coefficients satisfying $\sum_nn|B_n|<\infty$, and the sphere exerts no net force or torque on the fluid.

**Theorem (Lighthill, 1952; Blake, 1971).** Under the hypotheses above

$$
U=\frac23B_1 .
$$

The far-field stresslet is proportional to $B_2$: if $B_2\ne0$ the disturbance flow decays like $r^{-2}$, and if $B_2=0$ it decays at least like $r^{-3}$. When $B_1>0$ the swimmer is called a pusher if $B_2/B_1<0$ and a puller if $B_2/B_1>0$.

## Depends on

None.

## Proof depends on

- [Stokes flow past a sphere](../../../Physics/fluid-mechanics/stokes-settling-velocity/stokes-flow-past-a-sphere.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Squirmer model: Stokes equations outside a sphere with prescribed tangential slip expanded in the modes V_n
2. Lamb's general solution and the force-free and torque-free conditions, which isolate the first mode
3. Swimming speed 2B_1/3, the stresslet carried by the second mode, and the decay of the remaining far field

## Sources

- [M. J. Lighthill, *On the squirming motion of nearly spherical deformable bodies through liquids at very small Reynolds numbers*, Comm. Pure Appl. Math. 5 (1952), 109-118](https://doi.org/10.1002/cpa.3160050201)
- [J. R. Blake, *A spherical envelope approach to ciliary propulsion*, J. Fluid Mech. 46 (1971), 199-208](https://doi.org/10.1017/S002211207100048X)
