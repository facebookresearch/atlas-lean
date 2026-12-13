# Balbus–Hawley magnetorotational instability theorem

A weakly magnetized, perfectly conducting disk whose angular velocity decreases outward is linearly unstable, even when it is stable by the hydrodynamic Rayleigh criterion.

Let an ideal, incompressible, perfectly conducting fluid of density $\rho$ rotate with angular velocity $\Omega(R)$ and squared epicyclic frequency $\kappa^2=R\,d\Omega^2/dR+4\Omega^2$, threaded by a uniform vertical magnetic field $B_0\hat{\mathbf{z}}$, and let $v_A=B_0/\sqrt{4\pi\rho}$ be the Alfvén speed. For local axisymmetric perturbations proportional to $\exp[i(k_zz-\omega t)]$, neglecting vertical stratification, the linearized ideal MHD equations give

$$
\omega^4-\omega^2\left[\kappa^2+2k_z^2v_A^2\right]+k_z^2v_A^2\left[k_z^2v_A^2+\frac{d\Omega^2}{d\ln R}\right]=0.
$$

Then:

1. A mode with $\omega^2<0$ exists if and only if $k_z^2v_A^2<-d\Omega^2/d\ln R$. Hence for every $B_0\ne0$ the flow is linearly unstable whenever $d\Omega^2/dR<0$, independently of the sign of $\kappa^2$.

2. The maximum growth rate over $k_z$ is

    $$
    |\mathrm{Im}\,\omega|_{\max}=\frac{1}{2}\left|\frac{d\Omega}{d\ln R}\right|,
    $$

    which for Keplerian rotation $\Omega\propto R^{-3/2}$ equals $\frac{3}{4}\Omega$, attained at $k_z^2v_A^2=\frac{15}{16}\Omega^2$.

3. As $B_0\to0$ the unstable band extends to arbitrarily large $k_z$ while the maximum growth rate is independent of $B_0$.

## Depends on

- [Toomre–Safronov disk gravitational instability criterion](toomre-safronov-disk-gravitational-instability.md)

## Proof depends on

None.

## Sources

- S. A. Balbus and J. F. Hawley, A powerful local shear instability in weakly magnetized disks. I. Linear analysis, The Astrophysical Journal (1991).
- P. J. Armitage, *Astrophysics of Planet Formation*, 2nd edition, Cambridge University Press, 2020.
