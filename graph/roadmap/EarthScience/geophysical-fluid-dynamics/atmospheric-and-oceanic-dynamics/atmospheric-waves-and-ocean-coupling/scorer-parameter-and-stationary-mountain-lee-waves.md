# Scorer parameter and stationary mountain lee waves

Steady small-amplitude two-dimensional Boussinesq flow $U(z) \ne 0$ over sinusoidal terrain obeys $\hat w'' + (\ell^2 - k^2)\hat w = 0$ with Scorer parameter $\ell^2 = N^2/U^2 - U''/U$; for uniform $U > 0$ and $N$, waves with $k < \ell$ propagate vertically with phase lines tilting upstream, while $k > \ell$ decay with height.

Consider a nonrotating, inviscid, adiabatic Boussinesq fluid with background wind $U(z) \in C^2$ and buoyancy frequency $N(z)^2$ continuous, with $U(z) \ne 0$ for all $z \ge 0$ (no critical level), linearized about this state. For steady perturbations $w' = \mathrm{Re}[\hat w(z)e^{ikx}]$ with $k > 0$ over terrain $h(x) = h_0\cos kx$ with $h_0 \ne 0$, assume the terrain is small in the senses $k\lvert h_0\rvert \ll 1$, $N\lvert h_0\rvert/\lvert U(0)\rvert \ll 1$ and $\lvert h_0U'(0)/U(0)\rvert \ll 1$, so that the lower boundary condition linearizes to $w'(x, 0) = U(0)h'(x)$, that is $\hat w(0) = ikU(0)h_0$. Then

$$
\hat w'' + \left(\ell(z)^2 - k^2\right)\hat w = 0, \qquad \ell^2 = \frac{N^2}{U^2} - \frac{U''}{U}.
$$

For constant $U > 0$ and $N > 0$, so that $\ell = N/U$:

**Propagating case ($k < \ell$).** With $m = +\sqrt{\ell^2 - k^2}$, every bounded solution has the form $\hat w = C_+e^{imz} + C_-e^{-imz}$ with $C_+ + C_- = ikUh_0$, and its energy flux is $\langle p'w'\rangle = \rho_0Um(\lvert C_+\rvert^2 - \lvert C_-\rvert^2)/(2k)$. Impose the outgoing radiation condition at infinity: no incident, downward-propagating component, $C_- = 0$. Then $w' = -kUh_0\sin(kx + mz)$ and $\langle p'w'\rangle > 0$. Its phase lines $kx + mz = \mathrm{const}$ tilt upstream with height, and the upward flux of eastward momentum is $\rho_0\langle u'w'\rangle = -\tfrac12\rho_0mkU^2h_0^2 < 0$, a drag on the terrain.

**Evanescent case ($k > \ell$).** The bounded solution is $w' = -kUh_0e^{-\mu z}\sin kx$ with $\mu = \sqrt{k^2 - \ell^2}$; it decays with height and $\langle u'w'\rangle = 0$.

**Marginal case ($k = \ell$).** The bounded solution is $w' = -kUh_0\sin kx$ at every height.

When $\ell$ decreases with height, waves with $\ell(\text{aloft}) < k < \ell(\text{low levels})$ can be trapped as lee waves downstream.

## Depends on

- [Internal gravity wave dispersion and orthogonality of group and phase velocity](internal-gravity-wave-dispersion-and-orthogonal-group-velocity.md)

## Proof depends on

- [Internal gravity wave dispersion and orthogonality of group and phase velocity](internal-gravity-wave-dispersion-and-orthogonal-group-velocity.md)

## Expansion

The steady linear equations $Uu'_x + U'w' = -\pi_x$, $Uw'_x = -\pi_z + b'$, $Ub'_x + N^2w' = 0$ and $u'_x + w'_z = 0$ reduce, after eliminating $\pi$, $b'$ and $u'$, to the stated equation. For $U > 0$ and $k > 0$, the component $e^{imz}$ with $m > 0$ carries energy upward and $e^{-imz}$ carries it downward, so the radiation condition removes the latter. Continuity gives $u' = -(m/k)w'$ for the outgoing solution, and the $x$-momentum equation gives $p' = -\rho_0Uu'$, so $\langle p'w'\rangle = \rho_0U(m/k)\langle w'^2\rangle$, positive exactly for $m > 0$.

## Sources

- R. S. Scorer, Theory of waves in the lee of mountains, Quart. J. Roy. Meteor. Soc. 75 (1949), 41–56, [DOI:10.1002/qj.49707532308](https://doi.org/10.1002/qj.49707532308)
- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 9.4, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 7.7, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
