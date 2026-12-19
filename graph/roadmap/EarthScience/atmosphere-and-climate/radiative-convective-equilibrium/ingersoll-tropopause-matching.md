# Ingersoll’s grey tropopause matching relation

Consider Ingersoll’s plane-parallel column. Sunlight is absorbed only at the ground. One gas supplies the infrared opacity, with constant mass absorption coefficient $K>0$. A hydrostatic stratosphere in radiative equilibrium meets a convective troposphere at a common temperature and vapour concentration. The vapour mass fraction is uniform in the stratosphere.

Write $F>0$ for the constant net upward infrared flux and $g>0$ for gravitational acceleration. Use $\sigma>0$ for Stefan’s radiation constant. The molecular weights are $m>0$ for the mixture (an average) and $m_v>0$ for the vapour. At the tropopause let $T>0$ be the absolute temperature, $P_s(T)>0$ the saturation pressure of the vapour, $P_v>0$ its partial pressure and $\tau>0$ the vertical infrared optical depth measured from space. Take the relative humidity $\mu$ as a fraction, $0<\mu\leq 1$.

Suppose the Eddington temperature relation, the well-mixed hydrostatic optical depth and the humidity condition hold there:

$$
\sigma T^4=\frac{F}{2}\left(1+\frac32\tau\right),\qquad
\tau=\frac{K P_v m_v}{m g},\qquad P_v=\mu P_s(T).
$$

Then the flux and tropopause temperature satisfy

$$
\frac{F}{2\sigma}=\frac{T^4}{1+P_s(T)/P_0},\qquad
P_0=\frac{2mg}{3\mu K m_v}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. P. Ingersoll, [*The Runaway Greenhouse: A History of Water on Venus*](https://authors.library.caltech.edu/3987/1/INGjas69c.pdf), J. Atmos. Sci. 26 (1969), §2, pp. 1192–1193, equations (1), (2a), (3), the humidity substitution below (3), and (4). This is the implication at the interface, with the Planck function written out and positive humidity so that $P_0$ is defined. For comparison, the [finite grey column](eddington-grey-planetary-atmosphere.md) also imposes a boundary condition at the ground; only the local atmospheric relation is assumed here.
