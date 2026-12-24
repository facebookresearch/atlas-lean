# Ascent of a spherical thermal in stable stratification

Consider the spherical thermal model in a still fluid with constant buoyancy frequency $N>0$. During ascent the thermal entrains ambient fluid at a speed proportional to its rise speed. The momentum balance here uses the mass of the thermal alone, with no added mass.

Use dimensionless time $\tau=Nt$, where $t$ is time since release. Let $v$ be scaled volume, $m$ scaled vertical momentum, $f$ scaled total buoyancy and $z$ scaled height above release, with the scales fixed by the following equations and initial data. On $0<\tau<\pi$ let $v>0$ and suppose

$$
\frac{d(v^{4/3})}{d\tau}=m,\qquad
\frac{dm}{d\tau}=f,\qquad
\frac{df}{d\tau}=-m,\qquad
\frac{dz}{d\tau}=\frac{m}{v}.
$$

Assume $v,m,f,z$ are continuous on $[0,\pi]$ and differentiable in its interior, with $(v,m,f,z)=(0,0,1,0)$ at $\tau=0$. The zero-volume release specifies no initial value for $m/v$.

Then throughout $0\leq\tau\leq\pi$ the thermal's height is

$$
z(\tau)=4(1-\cos\tau)^{1/4}.
$$

## Depends on

- [Buoyancy frequency of a linear profile and its stability signs](../brunt-vaisala-from-gradient.md)

## Proof depends on

None.

## Sources

- [K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), §2.7, pp. 31–33, equations (2.7.16)–(2.7.22) and the ascending part of the solution on p. 33][emanuel1994convection].

[emanuel1994convection]: https://texmex.mit.edu/pub/emanuel/CLASS/12.S990/oxtwo.pdf
