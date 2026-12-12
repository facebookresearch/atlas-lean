# Cowling's axisymmetric anti-dynamo theorem

An axisymmetric flow cannot maintain an axisymmetric magnetic field against ohmic diffusion: every such field decays.

## Statement

Let $a>0$. Let $V=\{\mathbf{x}\in\mathbb{R}^3:|\mathbf{x}|<a\}$ be the conducting ball and $\hat{V}=\{|\mathbf{x}|>a\}$ the insulating exterior. Use cylindrical coordinates $(s,\phi,z)$ about the $z$-axis, and let $\eta>0$ be a constant magnetic diffusivity. The velocity field $\mathbf{u}:\overline{V}\times[0,\infty)\to\mathbb{R}^3$ is smooth and axisymmetric, meaning that its cylindrical components do not depend on $\phi$, and $\mathbf{u}$ and $\nabla\mathbf{u}$ are bounded uniformly in $t$. It is incompressible, $\nabla\cdot\mathbf{u}=0$, and tangent to the boundary, $\mathbf{u}\cdot\mathbf{n}=0$ on $|\mathbf{x}|=a$. Let $\mathbf{B}(\mathbf{x},t)$ be smooth on $\overline{V}$ and on the closure of $\hat{V}$ for each $t\ge0$, continuous across $|\mathbf{x}|=a$, and of order $|\mathbf{x}|^{-3}$ as $|\mathbf{x}|\to\infty$. It satisfies:

$$
\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B},\quad\nabla\cdot\mathbf{B}=0\quad\text{in }V,\qquad\nabla\times\mathbf{B}=\mathbf{0},\quad\nabla\cdot\mathbf{B}=0\quad\text{in }\hat{V}.
$$

If $\mathbf{B}(\cdot,t)$ is axisymmetric for every $t\ge0$, then:

$$
\lim_{t\to\infty}\int_{\mathbb{R}^3}|\mathbf{B}(\mathbf{x},t)|^2\,d^3\mathbf{x}=0.
$$

In particular, when $\mathbf{u}$ is steady, the only steady axisymmetric solution is $\mathbf{B}\equiv\mathbf{0}$ (Cowling's original form).

## Remarks

Write the meridional field as $\mathbf{B}_P=\nabla\times(A\,\hat{\boldsymbol{\phi}})$. Then $\chi=sA$ is carried by the meridional flow and diffused, with no source term, so $\chi$ decays. The azimuthal field $B_\phi$ is fed only by shearing of $\mathbf{B}_P$, so it decays as well. Geometrically, the obstruction appears at an O-type neutral point of the meridional field lines: there the induction term vanishes while diffusion does not.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)

## Proof depends on

None.

## Sources

- Cowling, T. G. (1933). The magnetic field of sunspots. *Monthly Notices of the Royal Astronomical Society* 94.
- Backus, G. and Chandrasekhar, S. (1956). On Cowling's theorem on the impossibility of self-maintained axisymmetric homogeneous dynamos. *Proceedings of the National Academy of Sciences of the USA* 42.
- Moffatt, H. K. (1978). *Magnetic Field Generation in Electrically Conducting Fluids*. Cambridge University Press.
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press.
