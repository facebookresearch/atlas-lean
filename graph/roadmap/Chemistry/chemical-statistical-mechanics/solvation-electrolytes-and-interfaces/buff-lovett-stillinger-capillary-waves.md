# Buff-Lovett-Stillinger Capillary-Wave Interface Broadening

In the capillary-wave model of a fluid interface without gravity, the mean-square height fluctuation grows like $\frac{kT}{2\pi\gamma}\ln(L/a)$ with lateral system size $L$, so the interfacial width diverges logarithmically.

Let $\gamma>0$ be the surface tension, $T>0$ the temperature, $a>0$ a molecular cutoff length and $L>a$ the lateral size of a periodic square $Q_L=[0,L)^2$. Let the interface height be a real field $h(x)=\sum_{\mathbf{q}\in\Gamma_L}h_{\mathbf{q}}e^{i\mathbf{q}\cdot x}$, $h_{-\mathbf{q}}=\overline{h_{\mathbf{q}}}$, with $\Gamma_L=\{\mathbf{q}=2\pi\mathbf{m}/L:\mathbf{m}\in\mathbb{Z}^2,\ 0<\lvert\mathbf{q}\rvert\leq 2\pi/a\}$, so the mean height is fixed at zero. Give the finitely many mode amplitudes the Gibbs measure with density proportional to $\exp(-\beta H[h])$, $\beta=1/(kT)$, where

$$
H[h]=\frac{\gamma}{2}\int_{Q_L}\lvert\nabla h\rvert^2dx=\frac{\gamma L^2}{2}\sum_{\mathbf{q}\in\Gamma_L}\lvert\mathbf{q}\rvert^2\lvert h_{\mathbf{q}}\rvert^2.
$$

Then $\langle\lvert h_{\mathbf{q}}\rvert^2\rangle=kT/(\gamma L^2\lvert\mathbf{q}\rvert^2)$, and for every $x$,

$$
\langle h(x)^2\rangle=\frac{kT}{4\pi^2\gamma}\sum_{\mathbf{m}\in\mathbb{Z}^2,\,0<\lvert\mathbf{m}\rvert\leq L/a}\frac{1}{\lvert\mathbf{m}\rvert^2}=\frac{kT}{2\pi\gamma}\ln\frac{L}{a}+O(1)\quad\text{as }L/a\to\infty,
$$

where the $O(1)$ term is bounded by a constant times $kT/\gamma$, independent of $L$ and $a$. In particular $\langle h^2\rangle\to\infty$ as $L\to\infty$ at fixed $a$.

## Context

Capillary waves explain why a free liquid-vapor interface has no intrinsic sharp width in the thermodynamic limit, and the logarithmic law is used to interpret X-ray reflectivity and simulation measurements of interfacial width. A gravitational field cuts off the divergence at the capillary length.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Gaussian measure factorizes over pairs $\{\mathbf{q},-\mathbf{q}\}$, and equipartition for the real and imaginary parts, each with energy $\gamma L^2\lvert\mathbf{q}\rvert^2(\cdot)^2$, gives the mode variance. Since $\langle h_{\mathbf{q}}h_{\mathbf{q}'}\rangle=0$ unless $\mathbf{q}'=-\mathbf{q}$, the variance of $h(x)$ is the sum of mode variances, which becomes the lattice sum after substituting $\mathbf{q}=2\pi\mathbf{m}/L$. The asymptotic $\sum_{0<\lvert\mathbf{m}\rvert\leq N}\lvert\mathbf{m}\rvert^{-2}=2\pi\ln N+O(1)$ follows by comparing the sum with the integral of $\lvert y\rvert^{-2}$ over the annulus $1\leq\lvert y\rvert\leq N$ using unit squares and the Lipschitz bound on $\lvert y\rvert^{-2}$ away from the origin. Prerequisites are finite-dimensional Gaussian integrals, discrete Fourier series on the torus, and lattice-point counting in discs.

## Sources

- F. P. Buff, R. A. Lovett and F. H. Stillinger, Interfacial density profile for fluids in the critical region, Phys. Rev. Lett. 15 (1965) 621-623. [doi:10.1103/PhysRevLett.15.621](https://doi.org/10.1103/PhysRevLett.15.621)
