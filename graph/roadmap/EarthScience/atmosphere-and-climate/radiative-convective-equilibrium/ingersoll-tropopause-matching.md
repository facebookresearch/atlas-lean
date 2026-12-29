# Ingersoll’s grey tropopause matching relation

**Physical setting.** In Ingersoll’s plane-parallel model, only the ground absorbs sunlight. One gas supplies the infrared opacity, with constant mass absorption coefficient $K>0$. Its mass fraction is uniform in the hydrostatic stratosphere, which is in radiative equilibrium. The model assumes a nearly saturated moist convective troposphere up to the tropopause. Neither temperature nor vapour concentration jumps at that interface.

The net upward infrared flux $F>0$ is constant in the radiative stratosphere. Write $g>0$ for gravitational acceleration and $\sigma>0$ for Stefan’s radiation constant. The molecular weights are $m>0$ for the mixture (an average) and $m_v>0$ for the vapour. At the tropopause let $T>0$ be the absolute temperature, $P_s(T)>0$ the saturation pressure of the vapour, $P_v>0$ its partial pressure and $\tau>0$ the vertical infrared optical depth measured from space.

**Conditional identity.** For the algebraic relation take any relative humidity fraction $0<\mu\leq 1$. This range is not a claim of near saturation throughout. Suppose the Eddington temperature relation, the well-mixed hydrostatic optical depth and the humidity condition hold at the tropopause:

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

- A. P. Ingersoll, [*The Runaway Greenhouse: A History of Water on Venus*](https://authors.library.caltech.edu/3987/1/INGjas69c.pdf), J. Atmos. Sci. 26 (1969), §2, p. 1192, (1), (2a), the matching assumptions between (2c) and (3), (3) and the humidity substitution below it; p. 1193, (4). The near-saturation assumption describes the model. The wider range of $\mu$ here specifies only the domain of the substitution in (4), with the Planck function written out and $\mu=0$ excluded so that $P_0$ is defined. For comparison, the [finite grey column](eddington-grey-planetary-atmosphere.md) also imposes a boundary condition at the ground; only the local atmospheric relation is assumed here.
