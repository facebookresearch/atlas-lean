# Zonal pressure balance and vorticity

In a planar incompressible shearing sheet let $\Omega>0$ be the rotation rate and $S=q\Omega$ the shear rate. Take $V:\mathbb R\to\mathbb R$ of class $C^1$ and $P:\mathbb R\to\mathbb R$ of class $C^2$.

The steady fields $u=0$, $v=-Sx+V(x)$ and $p=P(x)$ solve the sheet equations if and only if

$$
V(x)=\frac{P'(x)}{2\Omega}\qquad(x\in\mathbb R).
$$

In that case the absolute vertical vorticity is $\zeta(x)=(2-q)\Omega+P''(x)/(2\Omega)$.

## Depends on

- [Planar incompressible shearing sheet](planar-shearing-sheet.md)
- [Transport of absolute vorticity in the sheet](transport-of-absolute-vorticity.md)

## Proof depends on

- [Geostrophic velocity](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs*, arXiv:1708.09285v1 (2017; MNRAS acceptance recorded on the listing, read 2026-12-21), §3.3, (35)–(36), p. 5, and §3.4.3, (41), p. 6, pressure and vorticity conventions; $q_R=-q$, $q_Z=0$][latterPapaloizou2017localv1].

[latterPapaloizou2017localv1]: https://arxiv.org/abs/1708.09285v1
