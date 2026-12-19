# Ponomarenko's kinematic screw-dynamo theorem

Ponomarenko (1973), as presented in Moffatt and Dormy (2019, Ch. 6, §6.12, pp. 171-176), states that a solid cylinder of conducting fluid in helical rigid-body motion, embedded in a resting conductor, amplifies non-axisymmetric magnetic fields exponentially once its magnetic Reynolds number is large enough.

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

The mode must satisfy $\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B}$ and $\nabla\cdot\mathbf{B}=0$ in $s<a$ and in $s>a$. It must also be regular on the axis, decay as $s\to\infty$, and have $\mathbf{B}$ and the tangential electric field continuous across $s=a$. Moffatt and Dormy (2019, Ch. 6, §6.12, pp. 171-176), crediting Ponomarenko (1973), state that for every fixed ratio $W/(a\Omega)$ there is a finite threshold $R_m^\ast$ with the following property: for every $R_m>R_m^\ast$ there exist $k\ne0$ and $m=1$ for which such a mode exists with $\mathrm{Re}\,p>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ponomarenko, Yu. B. (1973). Theory of the hydromagnetic generator. *Journal of Applied Mechanics and Technical Physics* 14(6), pp. 775-778, [DOI:10.1007/bf00853190](https://doi.org/10.1007/bf00853190), credited for the theorem as presented in Moffatt and Dormy (2019), Ch. 6, §6.12, pp. 171-176 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge University Press, Ch. 6, §6.12 "The Ponomarenko dynamo", pp. 171-176, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691) (not read; unverified).
