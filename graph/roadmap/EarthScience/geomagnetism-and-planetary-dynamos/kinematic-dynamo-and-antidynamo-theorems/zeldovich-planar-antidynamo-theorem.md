# Zel'dovich's planar anti-dynamo theorem

A flow whose velocity has no component along one fixed direction cannot maintain a magnetic field: every finite-energy field decays.

## Statement

Let $\eta>0$ be constant. Let $\mathbf{u}=(u_x,u_y,0)$ be a smooth, incompressible velocity field on $\mathbb{R}^3\times[0,\infty)$, with $\nabla\cdot\mathbf{u}=0$. It may depend on all of $x,y,z,t$, but $\mathbf{u}$ and its first spatial derivatives are bounded. Let $\mathbf{B}$ be a smooth solution of:

$$
\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B},\qquad\nabla\cdot\mathbf{B}=0,
$$

whose initial field $\mathbf{B}(\cdot,0)$ is smooth with compact support, and for which $\mathbf{B}(\cdot,t)$ and $\nabla\mathbf{B}(\cdot,t)$ are square integrable for every $t\ge0$. Then:

$$
\lim_{t\to\infty}\int_{\mathbb{R}^3}|\mathbf{B}(\mathbf{x},t)|^2\,d^3\mathbf{x}=0.
$$

## Remarks

Because $u_z\equiv0$ and $\nabla\cdot\mathbf{u}=0$, the component $B_z$ satisfies the passive advection–diffusion equation $\partial_tB_z+\mathbf{u}\cdot\nabla{B_z}=\eta\nabla^2B_z$, so $\|B_z\|_{L^2}$ is nonincreasing and tends to zero. Once $B_z$ has decayed, the horizontal field can be expressed through a potential that obeys an advection–diffusion equation forced only by $B_z$, so it decays too. A two-dimensional flow with $\mathbf{u}=\mathbf{u}(x,y,t)$ is a special case.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)

## Proof depends on

None.

## Sources

- Zel'dovich, Ya. B. (1956). The magnetic field in the two-dimensional motion of a conducting turbulent liquid. *Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki*; English translation in *Soviet Physics JETP*.
- Moffatt, H. K. (1978). *Magnetic Field Generation in Electrically Conducting Fluids*. Cambridge University Press.
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press.
