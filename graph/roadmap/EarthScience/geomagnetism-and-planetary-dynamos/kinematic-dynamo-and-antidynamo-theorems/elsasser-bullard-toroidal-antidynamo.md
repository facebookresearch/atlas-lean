# Elsasser–Bullard–Gellman toroidal-velocity anti-dynamo theorem

Elsasser (1946) and Bullard and Gellman (1954), as presented in Moffatt and Dormy (2019, Ch. 6, §6.7, pp. 153-156) and Backus, Parker and Constable (1996, Ch. 6, §6.5.2, pp. 267-272), state that a velocity field in a conducting sphere with no radial component cannot maintain a magnetic field.

Let $a>0$, $V=\{|\mathbf{x}|<a\}$ and $\hat{V}=\{|\mathbf{x}|>a\}$, and let $\eta>0$ be constant. The velocity field $\mathbf{u}:\overline{V}\times[0,\infty)\to\mathbb{R}^3$ is smooth, incompressible ($\nabla\cdot\mathbf{u}=0$) and purely toroidal, meaning that $\mathbf{x}\cdot\mathbf{u}\equiv0$, and $\mathbf{u}$ and $\nabla\mathbf{u}$ are bounded uniformly in $t$. Equivalently, $\mathbf{u}=\nabla\times(\mathcal{T}\mathbf{x})$ for a scalar $\mathcal{T}$. Let $\mathbf{B}$ be smooth on each closed region, continuous across $|\mathbf{x}|=a$, of order $|\mathbf{x}|^{-3}$ at infinity, and satisfy:

$$
\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B}\ \text{in }V,\qquad\nabla\times\mathbf{B}=\mathbf{0}\ \text{in }\hat{V},\qquad\nabla\cdot\mathbf{B}=0\ \text{in }V\cup\hat{V}.
$$

Moffatt and Dormy (2019, Ch. 6, §6.7, pp. 153-156), crediting Elsasser (1946) and Bullard and Gellman (1954), state that the radial scalar $P=\mathbf{x}\cdot\mathbf{B}$ then satisfies the passive scalar equation below in $V$, and that $P$ is harmonic in $\hat{V}$:

$$
\partial_tP+\mathbf{u}\cdot\nabla{P}=\eta\nabla^2P.
$$

They conclude that:

$$
\lim_{t\to\infty}\int_{\mathbb{R}^3}|\mathbf{B}(\mathbf{x},t)|^2\,d^3\mathbf{x}=0.
$$

## Depends on

- [Mie–Elsasser poloidal–toroidal decomposition on spherical shells](../geomagnetic-fields-core-flux-and-solar-wind/mie-elsasser-poloidal-toroidal-decomposition.md)

## Proof depends on

None.

## Sources

- Elsasser, W. M. (1946). Induction effects in terrestrial magnetism. Part I. Theory. *Physical Review* 69(3-4), pp. 106-116, [DOI:10.1103/physrev.69.106](https://doi.org/10.1103/physrev.69.106), credited for the theorem as presented in Moffatt and Dormy (2019), Ch. 6, §6.7, pp. 153-156, and Backus, Parker and Constable (1996), Ch. 6, §6.5.2, pp. 267-272 (not read; unverified).
- Bullard, E. and Gellman, H. (1954). Homogeneous dynamos and terrestrial magnetism. *Philosophical Transactions of the Royal Society of London A* 247(928), pp. 213-278, [DOI:10.1098/rsta.1954.0018](https://doi.org/10.1098/rsta.1954.0018), credited for the theorem as presented in Moffatt and Dormy (2019), Ch. 6, §6.7, pp. 153-156, and Backus, Parker and Constable (1996), Ch. 6, §6.5.2, pp. 267-272 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition. Cambridge University Press, Ch. 6, §6.5.2 "Elsasser; Blackett and Runcorn; Bullard and Gellman", pp. 267-272 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge University Press, Ch. 6, §6.7 "The impossibility of dynamo action with purely toroidal motion", pp. 153-156, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691) (not read; unverified).
