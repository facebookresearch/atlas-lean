# Moffatt's helicity conservation theorem for three-dimensional Euler flow

For any smooth decaying or periodic solution of the three-dimensional incompressible Euler equations under conservative body forces, the total kinetic helicity $\mathcal{H}(t) = \int \mathbf{u} \cdot \boldsymbol{\omega} \, d^3 x$ is invariant in time and sign-indefinite.

**Theorem (Moffatt).** Let $M$ be either $\mathbb{R}^3$ or the flat three-torus $\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$, and let $(\mathbf{u}, p)$ be a $C^2$ solution of the three-dimensional incompressible Euler equations $\partial_t \mathbf{u} + (\mathbf{u} \cdot \nabla)\mathbf{u} = -\nabla p - \nabla\phi$, $\nabla \cdot \mathbf{u} = 0$ on $M \times I$ (with $\mathbf{u}, \nabla\mathbf{u}, p, \phi$ decaying sufficiently rapidly at infinity when $M = \mathbb{R}^3$, for example compactly supported vorticity $\boldsymbol{\omega} = \nabla \times \mathbf{u}$). Define the **kinetic helicity**

$$
\mathcal{H}(t) := \int_M \mathbf{u}(x, t) \cdot \boldsymbol{\omega}(x, t) \, d^3 x.
$$

Then:

1. **Local helicity balance:** The helicity density $h = \mathbf{u} \cdot \boldsymbol{\omega}$ satisfies the conservation-form identity

$$
\frac{\partial}{\partial t}(\mathbf{u} \cdot \boldsymbol{\omega}) + \nabla \cdot \left[ \mathbf{u}(\mathbf{u} \cdot \boldsymbol{\omega}) + \boldsymbol{\omega}\left(p + \phi - \frac{1}{2}|\mathbf{u}|^2\right) \right] = 0.
$$

2. **Global invariance and sign-indefiniteness:** Integrating over $M$ yields $\frac{d\mathcal{H}}{dt} = 0$ for all $t \in I$. Moreover, under spatial reflection $\mathbf{u}(x) \mapsto -\mathbf{u}(-x)$ one has $\boldsymbol{\omega}(x) \mapsto \boldsymbol{\omega}(-x)$ and $\mathcal{H} \mapsto -\mathcal{H}$. Since nonzero-helicity divergence-free fields exist (for instance, the periodic Beltrami field $\mathbf{u}(x) = (\sin x_3, \cos x_3, 0)$ on $\mathbb{T}^3$ obeys $\nabla \times \mathbf{u} = \mathbf{u}$ and has $\mathcal{H} = (2\pi)^3 > 0$, while its reflection has $\mathcal{H} = -(2\pi)^3 < 0$), $\mathcal{H}$ is a sign-indefinite quadratic invariant.

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- H. K. Moffatt, *The degree of knottedness of tangled vortex lines*, J. Fluid Mech. 35(1) (1969), 117–129, Section 2, [DOI:10.1017/s0022112069000991](https://doi.org/10.1017/s0022112069000991).
- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Section 2.1, [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001).
