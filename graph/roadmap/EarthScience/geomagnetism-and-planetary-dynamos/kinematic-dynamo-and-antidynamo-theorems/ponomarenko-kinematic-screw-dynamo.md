# Ponomarenko's kinematic screw-dynamo theorem

A solid cylinder of conducting fluid in helical rigid-body motion, embedded in a resting conductor, amplifies non-axisymmetric magnetic fields exponentially once its magnetic Reynolds number is large enough.

## Statement

Let $a,\eta>0$ and use cylindrical coordinates $(s,\phi,z)$. All of space is filled with a fluid of uniform diffusivity $\eta$. The prescribed steady velocity is:

$$
\mathbf{u}=\begin{cases}(0,\;\Omega{s},\;W),&s<a,\\(0,0,0),&s>a,\end{cases}
$$

where the constants $\Omega$ and $W$ are both nonzero. Define the magnetic Reynolds number:

$$
R_m=\frac{a\sqrt{a^2\Omega^2+W^2}}{\eta}.
$$

Look for normal modes of the form below, with $m\in\mathbb{Z}$, $k\in\mathbb{R}$ and $p\in\mathbb{C}$:

$$
\mathbf{B}=\mathrm{Re}\big[\hat{\mathbf{b}}(s)\,e^{i(m\phi+kz)+pt}\big].
$$

The mode must satisfy $\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B}$ and $\nabla\cdot\mathbf{B}=0$ in $s<a$ and in $s>a$. It must also be regular on the axis, decay as $s\to\infty$, and have $\mathbf{B}$ and the tangential electric field continuous across $s=a$. Then for every fixed ratio $W/(a\Omega)$ there is a finite threshold $R_m^\ast$ with the following property. For every $R_m>R_m^\ast$ there exist $k\ne0$ and $m=1$ for which such a mode exists with $\mathrm{Re}\,p>0$. In other words, the flow is a kinematic dynamo.

## Remarks

The radial profiles are modified Bessel functions: $I_m$ inside the cylinder and $K_m$ outside. The growth rate is fixed by the dispersion relation obtained from matching at $s=a$. The growing modes are non-axisymmetric, as Cowling's theorem requires, and need both rotation and axial motion. Pure rotation is planar and is excluded by Zel'dovich's theorem, while pure axial translation is a rigid shift. The velocity jump at $s=a$ concentrates the shear that drives the induction.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)
- [Cowling's axisymmetric anti-dynamo theorem](cowling-axisymmetric-antidynamo-theorem.md)
- [Zel'dovich's planar anti-dynamo theorem](zeldovich-planar-antidynamo-theorem.md)

## Proof depends on

None.

## Sources

- Ponomarenko, Yu. B. (1973). Theory of the hydromagnetic generator. *Journal of Applied Mechanics and Technical Physics*.
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press.
