# Backus's non-uniqueness theorem for geomagnetic scalar intensity

Knowing the magnitude of a planet's internal potential magnetic field everywhere on a sphere does not determine the field, even up to sign.

## Statement

Let $a>0$ and $S=\{|\mathbf{x}|=a\}$. Let $\mathcal{H}$ be the space of fields $\mathbf{B}=-\nabla{U}$ that satisfy all of the following: $U$ is harmonic in $|\mathbf{x}|>a$, $U=O(|\mathbf{x}|^{-2})$ as $|\mathbf{x}|\to\infty$, and $\mathbf{B}$ is continuous on $|\mathbf{x}|\ge{a}$. These are the fields of internal sources with no monopole. Then:

1. There exist $\mathbf{B},\mathbf{B}'\in\mathcal{H}$ with $\mathbf{B}'\ne\mathbf{B}$ and $\mathbf{B}'\ne-\mathbf{B}$, but $|\mathbf{B}|=|\mathbf{B}'|$ at every point of $S$.

2. More precisely, let $\mathbf{M},\mathbf{N}\in\mathcal{H}$ be nonzero with $\mathbf{M}\cdot\mathbf{N}=0$ on $S$. Then $\mathbf{B}=\mathbf{M}+\mathbf{N}$ and $\mathbf{B}'=\mathbf{M}-\mathbf{N}$ form such a pair, because of the identity below:

$$
|\mathbf{M}\pm\mathbf{N}|^2=|\mathbf{M}|^2+|\mathbf{N}|^2\pm2\,\mathbf{M}\cdot\mathbf{N}.
$$

Such $\mathbf{N}$ exists when $\mathbf{M}$ is the field of an axial dipole, $U_M=a\,(a/r)^2\cos\theta$. One example uses the unnormalized associated Legendre functions $P_n^1(x)=(1-x^2)^{1/2}P_n'(x)$ and takes:

$$
U_N=a\sum_{n\ \mathrm{odd}}c_n\Big(\frac{a}{r}\Big)^{n+1}P_n^1(\cos\theta)\cos\phi,\qquad{c_1}=1,\qquad{c_{n+2}}=-\frac{n(n+2)(2n+5)}{3(n+3)^2(2n+1)}\,c_n.
$$

The coefficients decay geometrically, since $|c_{n+2}/c_n|\to1/3$. Hence the series converges together with its derivatives for $r>a/\sqrt3$, and $\mathbf{N}$ is real-analytic on $|\mathbf{x}|\ge{a}$.

## Remarks

The recurrence expresses exactly the condition $\mathbf{M}\cdot\mathbf{N}=0$ on $S$, written in the basis $P_k^1(\cos\theta)\cos\phi$. For zonal fields the same condition forces $\mathbf{N}=\mathbf{0}$. The theorem shows that geomagnetic models built from intensity-only data are non-unique. A separate but related instability is the perpendicular-error effect near the magnetic equator.

## Depends on

- [Magnetic dipole field](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/magnetic-dipole-field.md)
- [Mie–Elsasser poloidal–toroidal decomposition on spherical shells](mie-elsasser-poloidal-toroidal-decomposition.md)

## Proof depends on

- [Magnetic dipole field](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/magnetic-dipole-field.md)

## Sources

- Backus, G. E. (1970). Non-uniqueness of the external geomagnetic field determined by surface intensity measurements. *Journal of Geophysical Research* 75.
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*. Cambridge University Press.
