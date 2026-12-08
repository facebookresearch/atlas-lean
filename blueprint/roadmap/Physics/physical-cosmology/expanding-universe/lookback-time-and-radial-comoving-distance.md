# Lookback time and radial comoving distance

The lookback time measures an interval on the cosmological clock; the radial comoving distance measures the separation of the same two comoving worldlines on today's spatial slice. Even for a photon, multiplying that time interval by $c$ does not in general give the comoving distance.

In an FLRW spacetime let $t$ be cosmic time, $a(t_0)=1$ today, and $a$ positive and continuously differentiable with $H=\dot a/a>0$ from emission at $t_e$ to reception at $t_0$. For a radial ray between comoving source and observer, set $z=1/a(t_e)-1$. Write $H(u)$ for the expansion rate at redshift $u$, and take $c>0$. The lookback time $t_{\rm L}=t_0-t_e$ and the line-of-sight comoving distance $D_C$ are

$$
t_{\rm L}(z)=\int_0^z\frac{du}{(1+u)H(u)},\qquad
D_C(z)=c\int_0^z\frac{du}{H(u)}.
$$

Both vanish at $z=0$; for every positive redshift in this interval, $c\,t_{\rm L}(z)<D_C(z)$ (derived here, not stated in the sources). Neither integral requires spatial flatness or a choice of matter content once $H(u)$ is given.

## Why the two integrals differ

Differentiate $1+u=1/a(t)$ to obtain $du/dt=-(1+u)H(u)$. The minus sign reverses the redshift limits when integrating forward from emission to reception. Cosmic time accumulates as $dt$, whereas a radial null ray covers a comoving interval of magnitude $c\,dt/a(t)$. The factor $1/a=1+u$ cancels from the distance integral but not from the time integral. For $z>0$, $1/(1+u)<1$ on $0<u\le z$; integrating the strictly smaller positive kernel gives $c\,t_{\rm L}<D_C$.

With $a(t_0)=1$, $D_C$ is a present-epoch radial proper distance, not the proper distance at emission (the latter is $D_C/(1+z)$). It is also not a brightness distance: transverse area, photon energy and arrival rate enter the flux calculation.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. W. Hogg, *Distance measures in cosmology*: [§4, line-of-sight comoving distance, Eq. (14)](https://ned.ipac.caltech.edu/level5/Hogg/Hogg4.html) and [§10, lookback time, Eq. (29)](https://ned.ipac.caltech.edu/level5/Hogg/Hogg10.html). Here $H(u)=H_0 E(u)$ in Hogg's notation.
- D. Tong, *Cosmology*, [§1.1.2, the FRW metric](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS2) and [§1.1.3, redshift](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS3): radial null propagation and the scale-factor ratio.
