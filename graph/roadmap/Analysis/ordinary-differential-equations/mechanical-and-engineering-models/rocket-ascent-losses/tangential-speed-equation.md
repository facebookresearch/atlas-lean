# Tangential speed equation for planar ascent

Let $t_b\ge 0$ and $g>0$ be real constants. Let $m,v,T,D,\gamma:[0,t_b]\to\mathbb R$ denote mass, speed, the component of thrust in the direction of motion, drag magnitude and flight-path angle, respectively. The angle is measured upwards from the local horizontal, and $g$ is the magnitude of the downward gravitational acceleration. Assume $m(t)>0$ and $D(t)\ge0$ throughout $[0,t_b]$ as conditions on the input data.

For these data, satisfying the tangential speed equation means that $v$ is continuous on $[0,t_b]$ and that at every $t\in(0,t_b)$ the ordinary derivative $\dot v(t)$ exists and satisfies

$$
m(t)\dot v(t)=T(t)-D(t)-m(t)g\sin\gamma(t).
$$

No derivative is required at an endpoint. If $t_b=0$, there is no interior point at which to impose the equation.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- R. Noomen, [*Flight and Orbital Mechanics*, AE2-104, lecture hours 25 and 26, “Launchers”](https://ocw.tudelft.nl/wp-content/uploads/AE2104-Orbital-Mechanics-Slides_13.pdf#page=40), TU Delft, 1 October 2012, slides 39–40. Here $T$ denotes the projected force written $F\cos(\alpha+\delta)$ there.
