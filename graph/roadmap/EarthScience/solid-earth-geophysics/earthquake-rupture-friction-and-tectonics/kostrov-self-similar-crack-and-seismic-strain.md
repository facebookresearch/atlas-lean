# Kostrov self-similar shear crack and seismic strain summation

A shear crack that grows at constant speed from a point under uniform stress drop has a self-similar slip profile proportional to $\sqrt{v^2t^2-r^2}$. Summing the moment tensors of the earthquakes in a volume gives exactly the average seismic strain of that volume.

Let a homogeneous isotropic elastic whole space have shear modulus $\mu>0$ and S speed $\beta$.

1. (Self-similar crack) In the antiplane (mode III) case, let a planar shear crack nucleate at time $0$ at the origin and grow symmetrically at constant speed $v\in(0,\beta)$, so that at time $t$ it occupies $|x|<vt$. Its faces are subject to a uniform stress drop $\Delta\tau>0$, and the medium is at rest before $t=0$. The elastodynamic problem has a unique self-similar solution, and the slip across the crack is

    $$D(x,t)=C\!\left(\frac v\beta\right)\frac{\Delta\tau}{\mu}\sqrt{v^2t^2-x^2},\qquad |x|<vt,$$

    where $C$ is an explicit positive function of $v/\beta$ (given by complete elliptic integrals) with $C(v/\beta)\to2$ as $v\to0$, which is the static elliptical crack. The analogous statement holds for a circular crack of radius $vt$ in three dimensions with slip proportional to $\sqrt{v^2t^2-r^2}$. The slip rate $\partial_tD=C(v/\beta)\,\frac{\Delta\tau}{\mu}\,v\,\big(1-x^2/(vt)^2\big)^{-1/2}$ depends only on $x/(vt)$, and both the slip rate and the stress have inverse-square-root singularities at the crack tips.

2. (Strain summation) Let $V$ be a region of volume $|V|$, and let earthquakes $n=1,\dots,N$ occur on fault surfaces $\Sigma_n\subset V$ with tangential slip $[u]^{(n)}$ and normals $\nu^{(n)}$, with moment tensors

    $$M^{(n)}_{ij}=\mu\int_{\Sigma_n}\big([u_i]^{(n)}\nu^{(n)}_j+[u_j]^{(n)}\nu^{(n)}_i\big)\,d\Sigma.$$

    The average inelastic (seismic) strain they produce in $V$ is

    $$\bar\varepsilon_{ij}=\frac{1}{2\mu|V|}\sum_{n=1}^{N}M^{(n)}_{ij}.$$

    If the earthquakes span a time interval of length $T$, the average seismic strain rate is $\bar\varepsilon_{ij}/T$. The tensor $\bar\varepsilon$ is trace-free, so seismic slip on faults produces no volume change.

## Depends on

- [Burridge–Knopoff elastodynamic representation theorem](../seismic-waves-sources-and-free-oscillations/burridge-knopoff-elastodynamic-representation.md)
- [Backus–Mulcahy indigenous source and double-couple moment tensor](../seismic-waves-sources-and-free-oscillations/backus-mulcahy-double-couple-moment-tensor.md)
- [Moment magnitude of an earthquake](../moment-magnitude-of-earthquakes/moment-magnitude.md)

## Proof depends on

- [Backus–Mulcahy indigenous source and double-couple moment tensor](../seismic-waves-sources-and-free-oscillations/backus-mulcahy-double-couple-moment-tensor.md)
- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Sources

- B. V. Kostrov, Selfsimilar problems of propagation of shear cracks, *Journal of Applied Mathematics and Mechanics* 28 (1964), pp. 1077–1087, [DOI:10.1016/0021-8928(64)90010-3](https://doi.org/10.1016/0021-8928(64)90010-3), credited for the self-similar circular shear crack solution in item 1, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565 (not read; unverified).
- B. V. Kostrov, Seismic moment and energy of earthquakes, and seismic flow of rock, *Izvestiya, Academy of Sciences, USSR, Physics of the Solid Earth* 1 (1974), pp. 13–21, credited for the volume-averaged seismic strain summation formula in item 2, as presented in C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 6 (Seismotectonics), pp. 300–350 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565, for item 1 (not read; unverified).
