# Planar incompressible shearing sheet

In a local Cartesian frame rotating at constant angular speed $\Omega>0$, let $x$ increase radially outward and $y$ in the direction of orbital motion. Write $q$ for the negative logarithmic slope of the disk's angular velocity with radius at the reference orbit. Set $S=q\Omega$. The background shear is $(0,-Sx)$; $q=3/2$ denotes Keplerian shear.

Use the inviscid, constant-density model with no vertical motion, dependence on height or vertical shear. The total velocity $(u,v)$ in this frame and the pressure per unit density $p$ are real $C^1$ fields on the plane over an open time interval. A solution obeys

$$
\begin{aligned}
D u-2\Omega v&=2\Omega S x-\partial_x p,\\
D v+2\Omega u&=-\partial_y p,\\
\partial_x u+\partial_y v&=0,
\end{aligned}
\qquad D=\partial_t+u\partial_x+v\partial_y .
$$

Here $D$ is the material derivative. The background shear is included in $v$, not added to it.

## Depends on

- [Coordinate partial derivative](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

None.

## Sources

- [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs*, arXiv:1708.09285v1 (2017; MNRAS acceptance recorded on the listing, read 2026-12-21), §2.3, (16)–(17), p. 3; (24)–(25), p. 4; §3.3, (34)–(36), p. 5; $q_R=-q$, $q_Z=0$, $p=P/\rho_0$][latterPapaloizou2017localv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II.C, (17), (22), p. 4, shear convention][armitage2022diskv1].
- [G. I. Ogilvie, *Astrophysical fluid dynamics*, arXiv:1604.03835v1 (2016), §2.2, (2.2), p. 5, material derivative][ogilvie2016afdv1].

[latterPapaloizou2017localv1]: https://arxiv.org/abs/1708.09285v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
[ogilvie2016afdv1]: https://arxiv.org/abs/1604.03835v1
