# Ponomarenko's kinematic screw-dynamo theorem

A solid cylinder of conducting fluid in helical rigid-body motion, embedded in a resting conductor, amplifies non-axisymmetric magnetic fields exponentially once its magnetic Reynolds number is large enough.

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

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)
- [Cowling's axisymmetric anti-dynamo theorem](cowling-axisymmetric-antidynamo-theorem.md)
- [Zel'dovich's planar anti-dynamo theorem](zeldovich-planar-antidynamo-theorem.md)

## Proof depends on

None.

## Sources

- Ponomarenko, Yu. B. (1973). Theory of the hydromagnetic generator. *Journal of Applied Mechanics and Technical Physics*, pp. 775-778, [DOI:10.1007/bf00853190](https://doi.org/10.1007/bf00853190).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691).
