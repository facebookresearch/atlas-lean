# Mean free path of hard-sphere molecules

For a dilute gas of hard spheres of diameter $d$ at number density $n$, the collision cross-section is $\sigma = \pi d^2$, the mean collision rate per molecule is $\sqrt2\,n\sigma\bar v$ and the mean free path is $\ell = 1/(\sqrt2\,n\sigma)$, where $\bar v$ is the Maxwell–Boltzmann mean speed.

**Model and collision law.** For $d,n>0$ set $\sigma = \pi d^2$. A test particle moving in a straight line at speed $w>0$ through fixed targets whose centres form a Poisson point process of intensity $n$ in $\mathbb R^3$, colliding with the first target whose centre comes within distance $d$ of its path, and starting with no target centre within distance $d$ of its initial position (equivalently, conditioned on that ball being empty), travels a free distance that is exponential with survival probability $e^{-n\sigma x}$ and mean $1/(n\sigma)$. In a gas in Maxwell–Boltzmann equilibrium at temperature $T$ with molecular mass $m$, the mean relative speed of two molecules is $\sqrt2\,\bar v$ with $\bar v = \sqrt{8k_BT/(\pi m)}$ the [mean speed](../../../Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mean-speed.md); the collision rate per molecule is $\nu = \sqrt2\,n\sigma\bar v$, the mean free time $\tau = 1/\nu$ and the mean free path

$$\ell = \frac{\bar v}{\nu} = \frac{1}{\sqrt2\,n\sigma}.$$

The elementary estimate $\ell\approx1/(n\sigma)$ ignores the motion of the targets and differs by the factor $\sqrt2$.

## Depends on

- [Mean speed of the Maxwell–Boltzmann distribution](../../../Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mean-speed.md)

## Proof depends on

- [Mean speed of the Maxwell–Boltzmann distribution](../../../Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mean-speed.md)

## Expansion

Given an empty starting ball, the particle survives to distance $x$ iff no centre lies in the set of points within $d$ of the path segment of length $x$ but outside that ball, whose volume is exactly $\pi d^2x$, so the survival probability is $e^{-n\sigma x}$, equal to $1$ at $x=0$. Without the condition the particle collides at once with probability $1-e^{-4\pi nd^3/3}$ (a centre already within $d$ of the start), and the mean free distance is $e^{-4\pi nd^3/3}/(n\sigma)$. The relative velocity of two independent Maxwellian velocities is Maxwellian with the reduced mass $m/2$, so its mean speed is $\sqrt2\,\bar v$. Dilute means $nd^3\ll1$, so that collisions are binary and $\ell\gg d$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 43-1 and 43-2: [Chapter 43](https://www.feynmanlectures.caltech.edu/I_43.html).
- J. Tatum, *Heat and Thermodynamics*, [§6.6, “Collisions”](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Heat_and_Thermodynamics_(Tatum)/06%3A_Properties_of_Gases/6.06%3A_Collisions), for the hard-sphere cross-section and the moving-target mean free path at Maxwell–Boltzmann equilibrium.
