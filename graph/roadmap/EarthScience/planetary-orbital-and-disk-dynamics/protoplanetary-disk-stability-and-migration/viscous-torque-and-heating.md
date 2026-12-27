# Viscous torque and shear heating of a disk annulus

At radius $R>0$ in a thin axisymmetric disk let the differentiable angular velocity $\Omega(R)$ be independent of height $z$. Let $\Sigma>0$ be the surface density. The dynamic viscosity $\mu(z)\ge 0$ is integrable on the real line; define the effective kinematic viscosity $\nu$ by $\nu\Sigma=\int_{\mathbb R}\mu(z)\,dz$.

With shear stress $T_{R\phi}=\mu R\Omega'$ and heating per unit volume $q^+=T_{R\phi}R\Omega'$, the outward torque across the cylinder and the heating per unit area of disk plane are

$$
\mathcal G=-2\pi R^2\int_{\mathbb R}T_{R\phi}\,dz
=-2\pi\nu\Sigma R^3\Omega',\qquad
Q^+=\int_{\mathbb R}q^+\,dz=\nu\Sigma(R\Omega')^2.
$$

For Keplerian rotation $\Omega(R)=\sqrt{GM/R^3}$ with $G,M>0$, the heating is $Q^+=\tfrac94\nu\Sigma\Omega^2$, counting both faces together.

## Depends on

- [Radial flux balances for a thin disk](thin-disk-flux-balances.md)

## Proof depends on

None.

## Sources

- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §III.A.1, pp. 14–15, (104), (106)–(108), (111); §III.A.2, (120)–(122); $\mathcal G$ denotes the torque $G$][armitage2022diskv1].

[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
