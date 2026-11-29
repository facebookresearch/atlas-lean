# Mean-free-path estimates of diffusivity and thermal conductivity

The elementary mean-free-path model of a dilute gas gives the diffusion coefficient $D = \ell\bar v/3$ and the thermal conductivity $\kappa = nc_v\ell\bar v/3$, with $c_v$ the heat capacity per molecule; since $\ell\propto1/n$, $\kappa$ does not depend on the density at fixed temperature.

**Model and definitions.** Molecules of number density $n$ move with mean speed $\bar v$ and [mean free path](mean-free-path-of-hard-sphere-molecules.md) $\ell$; across a plane normal to $x$, the molecules crossing carry the properties they had at their last collision, on average a distance of order $\ell$ upstream. With a gradient of the density $n_A(x)$ of a tagged species, the net flux is $J = -D\,dn_A/dx$ with $D = \tfrac13\ell\bar v$ (Fick's law). With a temperature gradient, the net heat flux is $q = -\kappa\,dT/dx$ with $\kappa = \tfrac13nc_v\ell\bar v$ (Fourier's law). For hard spheres $\ell = 1/(\sqrt2\,n\sigma)$, so

$$\kappa = \frac{c_v\bar v}{3\sqrt2\,\sigma},$$

independent of $n$; the same argument gives the viscosity $\eta = \tfrac13nm\bar v\ell$, also independent of $n$.

## Depends on

- [Mean free path of hard-sphere molecules](mean-free-path-of-hard-sphere-molecules.md)

## Proof depends on

- [Mean free path of hard-sphere molecules](mean-free-path-of-hard-sphere-molecules.md)

## Expansion

The factor $\tfrac13$ is the average of $\cos^2$ over directions in the flux-of-crossings estimate. These coefficients are model definitions with order-one numerical prefactors; the Chapman–Enskog solution of the Boltzmann equation gives different prefactors while keeping the scalings $D\propto\ell\bar v$ and $\kappa\propto\bar v/\sigma$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 43-5 and 43-6: [Chapter 43](https://www.feynmanlectures.caltech.edu/I_43.html).
