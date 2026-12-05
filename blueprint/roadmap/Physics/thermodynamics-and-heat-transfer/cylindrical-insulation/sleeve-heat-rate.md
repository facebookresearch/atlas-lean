# Heat rate from a cylindrical sleeve to an ambient fluid

A sleeve and its outer convective film carry the same steady heat rate. The sleeve resistance grows with outer radius, while the film resistance uses the increasing outside area.

**Theorem.** Fix inner radius $a>0$, outer radius $b\ge a$, length $L>0$, conductivity $k>0$ and outer heat transfer coefficient $h>0$. Hold the inner surface at $T_i$ and the distant fluid at $T_\infty$. For $b>a$ assume a steady radial Fourier state, perfect contact, and uniform convection with constant $h$ as the only outer heat transfer. For $b=a$ apply that same convection law to the bare surface at $T_i$. In either case the signed outward heat rate is

$$
Q(b)=\frac{T_i-T_\infty}{R_{\mathrm{s}}(a,b)+(2\pi bLh)^{-1}},\qquad R_{\mathrm{s}}(a,b)=\frac{\log(b/a)}{2\pi kL}.
$$

**Proof.** For $b>a$, let $T_s=T(b)$ be the outer surface temperature and set $T(a)=T_i$. Integrating $T'(r)=-Q/(2\pi rLk)$ across the sleeve gives $T_i-T_s=Q R_{\mathrm{s}}(a,b)$. The film law on area $2\pi bL$ gives $T_s-T_\infty=Q/(2\pi bLh)$. Add the two drops. For $b=a$, the film law directly gives $Q(a)=2\pi aLh(T_i-T_\infty)$ and the sleeve resistance is zero. The total resistance is strictly positive in both cases. The heat rate reverses sign when the temperature difference does; it is not a flux per unit area.

## Depends on

- [Steady radial Fourier model for a cylindrical sleeve](steady-radial-fourier-model.md)
- [Radial conduction resistance of a cylindrical sleeve](sleeve-resistance.md)
- [Convective heat rate](../range-guarded-empirical-heat-transfer-correlatio/convective-heat-rate.md)

## Proof depends on

- [Steady radial Fourier model for a cylindrical sleeve](steady-radial-fourier-model.md)
- [Radial conduction resistance of a cylindrical sleeve](sleeve-resistance.md)
- [Convective heat rate](../range-guarded-empirical-heat-transfer-correlatio/convective-heat-rate.md)

## Sources

- J. H. Lienhard V and J. H. Lienhard IV, [*A Heat Transfer Textbook*, sixth edition, version 6.00](https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf), §2.3, Examples 2.4–2.5, equations (2.21)–(2.26), pp. 66–69, and the bare-cylinder comparison in Example 2.6.
