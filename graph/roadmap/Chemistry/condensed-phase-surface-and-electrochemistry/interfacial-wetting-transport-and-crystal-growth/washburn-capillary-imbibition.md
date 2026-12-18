# Lucas–Washburn Law of Capillary Imbibition

A wetting liquid sucked into a thin horizontal capillary by its meniscus, against Poiseuille friction alone, penetrates a distance growing as the square root of time, $l(t)=\sqrt{\gamma r\cos\theta\,t/(2\eta)}$.

Let a horizontal cylindrical capillary of radius $r>0$ be connected at $l=0$ to a reservoir of a Newtonian liquid of viscosity $\eta>0$ and surface tension $\gamma>0$, at the same pressure as the gas ahead of the meniscus, and let the liquid meet the wall at a constant contact angle $\theta\in[0,\pi/2)$. Let $l(t)\ge0$ be the penetration length. Assume that inertia, gravity, entrance effects and the resistance of the displaced gas are negligible, that the flow behind the meniscus is fully developed Poiseuille flow at every instant, and that the meniscus is a spherical cap so the capillary pressure is $2\gamma\cos\theta/r$ by the Young–Laplace equation. Then the mean velocity satisfies

$$
\frac{dl}{dt}=\frac{r^2}{8\eta\,l}\cdot\frac{2\gamma\cos\theta}{r}=\frac{\gamma r\cos\theta}{4\eta\,l}\qquad(l>0).
$$

With initial condition $l(0)=0$ this has the unique continuous solution, positive for $t>0$,

$$
l(t)=\sqrt{\frac{\gamma r\cos\theta}{2\eta}\,t}\qquad(t\ge0),
$$

and more generally $l(t)^2=l(0)^2+\gamma r\cos\theta\,t/(2\eta)$. If $\theta\ge\pi/2$ there is no spontaneous imbibition.

## Context

The Lucas–Washburn law is the basic model of wicking and capillary uptake in paper, textiles, soils, porous catalysts and chromatography media, where it is applied with an effective pore radius, and of capillary filling in microfluidic devices.

## Depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Proof depends on

- [Young–Laplace Equation for Capillary Pressure](young-laplace-capillary-pressure.md)

## Expansion

Hagen–Poiseuille flow in a tube of length $l$ under pressure drop $\Delta p$ has mean velocity $r^2\Delta p/(8\eta l)$; a spherical-cap meniscus meeting the wall at angle $\theta$ has radius $r/\cos\theta$, so the Young–Laplace jump is $2\gamma\cos\theta/r$. The resulting ODE is $\frac{d}{dt}(l^2)=\gamma r\cos\theta/(2\eta)$, which integrates directly; at $l(0)=0$ the right side of the original equation is singular, and uniqueness among continuous nonnegative solutions positive for $t>0$ follows by working with $l^2$, which satisfies a regular linear ODE. The infinite initial velocity signals that the neglected inertial terms dominate at very short times, so the law describes the viscous regime. Prerequisites are the Hagen–Poiseuille solution of the Stokes equations in a cylinder, the quasi-steady approximation, and the change of variables to $l^2$ for the singular initial-value problem.

## Sources

- [E. W. Washburn, The dynamics of capillary flow, Phys. Rev. 17 (1921) 273–283](https://doi.org/10.1103/PhysRev.17.273)
