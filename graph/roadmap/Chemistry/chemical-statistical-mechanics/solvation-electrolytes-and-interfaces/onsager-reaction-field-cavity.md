# Onsager Reaction-Field Theorem for a Spherical Cavity

A point dipole at the center of an empty spherical cavity in a dielectric of permittivity $\varepsilon$ feels a uniform reaction field $\frac{2(\varepsilon-1)}{2\varepsilon+1}\frac{\boldsymbol{\mu}}{a^3}$, and a uniform applied field penetrates the empty cavity enhanced by $\frac{3\varepsilon}{2\varepsilon+1}$.

Work in Gaussian units. Let $a>0$, let the ball $\lvert x\rvert<a$ be vacuum and $\lvert x\rvert>a$ be a homogeneous linear isotropic dielectric with dielectric constant $\varepsilon>0$. (a) For a point dipole $\boldsymbol{\mu}\in\mathbb{R}^3$ at the origin, the unique potential that is harmonic away from the origin, has the dipole singularity $\boldsymbol{\mu}\cdot x/\lvert x\rvert^3$ at the origin, decays at infinity, and satisfies continuity of the potential and of the normal component of the displacement at $\lvert x\rvert=a$ is

$$
\phi(x)=\frac{\boldsymbol{\mu}\cdot x}{\lvert x\rvert^3}-\mathbf{R}\cdot x\ \ (\lvert x\rvert<a),\qquad \phi(x)=\frac{3}{2\varepsilon+1}\frac{\boldsymbol{\mu}\cdot x}{\lvert x\rvert^3}\ \ (\lvert x\rvert>a),
$$

with the uniform reaction field

$$
\mathbf{R}=\frac{2(\varepsilon-1)}{2\varepsilon+1}\frac{\boldsymbol{\mu}}{a^3}.
$$

The reaction-field energy of the dipole is $-\frac12\boldsymbol{\mu}\cdot\mathbf{R}=-\frac{(\varepsilon-1)\lvert\boldsymbol{\mu}\rvert^2}{(2\varepsilon+1)a^3}$. (b) With no dipole and potential $-\mathbf{E}_0\cdot x+O(\lvert x\rvert^{-2})$ at infinity, the field in the empty cavity is the uniform cavity field $\mathbf{G}=\frac{3\varepsilon}{2\varepsilon+1}\mathbf{E}_0$. (c) Combining (a) and (b) for polarizable point dipoles of permanent moment $\mu_0$ at number density $N$ and temperature $T$, with the cavity radius fixed by $\frac{4\pi}{3}Na^3=1$ and polarizability fixed by $\frac{n^2-1}{n^2+2}=\frac{4\pi N\alpha}{3}$, linear response gives Onsager's equation

$$
\frac{(\varepsilon-n^2)(2\varepsilon+n^2)}{\varepsilon(n^2+2)^2}=\frac{4\pi N\mu_0^2}{9kT}.
$$

## Context

The reaction field is the basic object of continuum solvation models of polar molecules, and Onsager's equation corrected the Debye theory of polar liquids, which incorrectly predicted a ferroelectric catastrophe.

## Depends on

None.

## Proof depends on

None.

## Expansion

Parts (a) and (b) are separation of variables in spherical coordinates: only the $\ell=1$ harmonic is excited, and the two interface conditions give two linear equations whose determinant is $2\varepsilon+1\neq 0$; uniqueness follows from the energy identity for the transmission problem. Part (c) self-consistently solves for the mean moment of a polarizable dipole in the cavity field plus reaction field, averages the permanent dipole orientation to first order in the field (Langevin linearization), and eliminates $\alpha$ and $a$ using the stated identifications. Prerequisites are uniqueness for transmission problems for Laplace's equation, the $\ell=1$ spherical-harmonic solutions, and the linear-response Langevin average.

## Sources

- L. Onsager, Electric moments of molecules in liquids, J. Am. Chem. Soc. 58 (1936) 1486-1493. [doi:10.1021/ja01299a050](https://doi.org/10.1021/ja01299a050)
