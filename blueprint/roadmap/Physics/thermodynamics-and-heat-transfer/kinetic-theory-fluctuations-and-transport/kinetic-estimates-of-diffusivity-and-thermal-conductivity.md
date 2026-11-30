# Mean-free-path estimates of diffusivity and thermal conductivity

The elementary mean-free-path model of a dilute gas gives the diffusion coefficient $D = \ell\bar v/3$ and a thermal conductivity $\kappa = a\,nc_v\ell\bar v$ with an order-one model constant $a$; since $\ell\propto1/n$, $\kappa$ does not depend on the density at fixed temperature.

**Model and definitions.** Molecules of number density $n$ move with mean speed $\bar v$ and [mean free path](mean-free-path-of-hard-sphere-molecules.md) $\ell$, and $c_v$ is the heat capacity per molecule. Across a plane normal to $x$, the molecules crossing carry the properties they had at their last collision, a distance of order $\ell$ upstream.

1. With a gradient of the density $n_A(x)$ of a tagged species, the net flux is $J = -D\,dn_A/dx$ with $D = \tfrac13\ell\bar v$ (Fick's law).
2. With a temperature gradient, the net heat flux is $q = -\kappa\,dT/dx$ with $\kappa = a\,nc_v\ell\bar v$ (Fourier's law), where the constant $a>0$ depends on how the crossings are averaged: the direction average used for $D$ gives $a = \tfrac13$, and the simpler count of Feynman's Eq. (43.42), $\kappa = knl\bar v/(\gamma-1)$ with $c_v = k/(\gamma-1)$, gives $a = 1$.
3. For hard spheres $\ell = 1/(\sqrt2\,n\sigma)$, so $\kappa = a\,c_v\bar v/(\sqrt2\,\sigma)$, independent of $n$ for every value of $a$.

## Depends on

- [Mean free path of hard-sphere molecules](mean-free-path-of-hard-sphere-molecules.md)

## Proof depends on

- [Mean free path of hard-sphere molecules](mean-free-path-of-hard-sphere-molecules.md)

## Expansion

The factor $\tfrac13$ in item 1 is the average of $\cos^2$ over directions in the flux-of-crossings estimate, as in Feynman's derivation of Eq. (43.27); the same direction average applied to the energy flux gives $a = \tfrac13$ in item 2, as in Tong's Eq. (1.13), $\kappa = \tfrac13 c_V\ell\langle v\rangle$ with $c_V = nc_v$ the heat capacity per unit volume. Item 3 substitutes the hard-sphere mean free path into item 2; its moving-target value $n\ell = 1/(\sqrt2\,\sigma)$ is the Maxwell–Boltzmann value in Tatum, §6.6, with $\sigma = \pi d^2$. Feynman's Eq. (43.43), $\kappa = c_v\bar v/\sigma_c$, uses the cruder relation $n\ell\sigma_c = 1$ in place of the factor $\sqrt2$ of the mean-free-path page. All of these are model estimates with order-one prefactors; the Chapman–Enskog solution of the Boltzmann equation gives other prefactors while keeping the scalings $D\propto\ell\bar v$ and $\kappa\propto c_v\bar v/\sigma$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 43-5, Eqs. (43.26)–(43.27), and Sec. 43-6, Eqs. (43.41)–(43.43): [Chapter 43](https://www.feynmanlectures.caltech.edu/I_43.html).
- J. Tatum, *Heat and Thermodynamics*, [§6.6, “Collisions”](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Heat_and_Thermodynamics_(Tatum)/06%3A_Properties_of_Gases/6.06%3A_Collisions), for the hard-sphere cross-section and the moving-target mean free path at Maxwell–Boltzmann equilibrium.
- D. Tong, *Lectures on Kinetic Theory*, University of Cambridge, Sec. 1.3.3, "Thermal Conductivity", Eqs. (1.12)–(1.13): [Chapter 1](http://damtp.cam.ac.uk/user/tong/kintheory/one.pdf).
