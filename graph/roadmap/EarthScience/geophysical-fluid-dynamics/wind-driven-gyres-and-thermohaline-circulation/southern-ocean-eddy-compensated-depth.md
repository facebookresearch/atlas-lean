# Middepth stratification with eddy compensation in the Southern Ocean

Nikurashin and Vallis model the zonal means of circulation and stratification
beneath the main thermocline. Their basin spans the equator and opens onto a
southern circumpolar channel where no topographic barrier blocks the flow.
The reduced wind-driven balance here retains the eddy return flow.

Let $L_x>0$ be the basin's east–west span and $l_s>0$ the north–south width
of the channel. Use a reference density $\rho_0>0$, characteristic eastward
wind stress $\tau_0>0$, eddy diffusivity $K_e\geq 0$ and positive Coriolis frequency
**magnitudes** $f_1$ in the south and $f_3$ in the north. Let $\Delta b>0$ be
the buoyancy range of the density surfaces that outcrop both in the channel
and at high northern latitudes. All these parameters are real.

Let $h>0$ be the depth marking the base of the middepth cell. It is the depth
in the basin of the first isopycnal encountered going down whose outcrop is
confined to the southern channel. Suppose the residual channel transport
$\Psi_1$ (Ekman inflow less eddy return) balances northern deep-water
formation $\Psi_3$ in the reduced equations with upwelling from basin
mixing set to zero:

$$
\Psi_1=\left(\frac{\tau_0}{\rho_0 f_1}-K_e\frac{h}{l_s}\right)L_x,
\qquad \Psi_3=\frac{\Delta b\,h^2}{f_3},\qquad \Psi_1=\Psi_3.
$$

Then the depth scale of the middepth stratification is

$$
h=\sqrt{\frac{\tau_0 f_3 L_x}{\rho_0 f_1\Delta b}}
  \left(\sqrt{1+\alpha^2}-\alpha\right),
\qquad
\alpha=\frac{K_e}{2l_s}\sqrt{\frac{\rho_0 L_x f_1 f_3}{\tau_0\Delta b}}.
$$

## Depends on

- [Vertically integrated Ekman transport](../ekman-transport-and-ekman-pumping/ekman-transport.md)

## Proof depends on

None.

## Sources

- M. Nikurashin and G. Vallis, [*A Theory of the Interhemispheric Meridional Overturning Circulation and Associated Stratification*](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf), Journal of Physical Oceanography 42 (2012), 1652–1667, §3, pp. 1656–1657, opening and channel formulation, equations (3.1)–(3.4), and p. 1659, text after (3.9); §4a, pp. 1660–1661, equations (4.1)–(4.3), (4.8)–(4.9) and the parameter expression in (4.10).
