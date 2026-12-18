# Middepth stratification with eddy compensation in the Southern Ocean

Consider the wind-driven limit of Nikurashin and Vallis's middepth overturning
model. A basin spanning the equator opens onto a southern circumpolar channel.
Set basin upwelling due to mixing to zero, but retain the eddy return flow.

Let $L_x>0$ be the basin's east–west span and $l_s>0$ the north–south width
of the channel. Use a reference density $\rho_0>0$, wind stress $\tau_0>0$
directed eastward, eddy diffusivity $K_e\geq 0$ and positive Coriolis frequency
**magnitudes** $f_1$ in the south and $f_3$ in the north. Let $\Delta b>0$ be
the buoyancy range of the density surfaces that outcrop both in the channel
and at high northern latitudes. All these parameters are real.

For a real depth scale $h>0$, suppose the residual transport $\Psi_1$ in the
channel (Ekman inflow less eddy return) balances northern deep-water formation
$\Psi_3$ according to the scaling equations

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

- M. Nikurashin and G. Vallis, [*A Theory of the Interhemispheric Meridional Overturning Circulation and Associated Stratification*](https://gkvallis.github.io/papers/Nikurashin_Vallis12.pdf), Journal of Physical Oceanography 42 (2012), 1652–1667, §3, p. 1657, equations (3.2)–(3.4), and §4a, pp. 1660–1661, equations (4.1)–(4.3), (4.8)–(4.9) and the parameter expression in (4.10).
