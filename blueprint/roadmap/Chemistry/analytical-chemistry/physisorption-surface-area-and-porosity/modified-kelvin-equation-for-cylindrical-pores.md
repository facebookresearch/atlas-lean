# Modified Kelvin equation for cylindrical pores

The modified Kelvin equation is the classical equilibrium estimate of the relative pressure of pore condensation in a cylindrical pore, with meniscus curvature fixed by the radius minus the pre-adsorbed film thickness.

For a cylindrical pore of radius $r_p$ whose walls carry the adsorbed multilayer film formed before pore condensation,
of thickness $t_c$ with $0 \le t_c < r_p$, the modified Kelvin equation (the report's Eqn (7)) estimates the relative
pressure $p/p^\circ$ of pore condensation by

$$
\ln\frac{p}{p^\circ} = -\frac{2\gamma V_m}{RT\,(r_p - t_c)},
$$

where $\gamma > 0$ is the surface tension, $V_m > 0$ the molar volume of the bulk liquid, $p^\circ > 0$ its saturation
pressure, $T > 0$ the temperature and $R > 0$ the gas constant.

## Remarks

Hence $0 < p/p^\circ < 1$, and with the fluid parameters fixed the estimated
pressure increases with the effective radius $r_p - t_c$ (not with $r_p$ when $t_c$ also changes). When $t_c$ is taken
from a thickness curve that itself depends on $p/p^\circ$, the relation is implicit in the pressure.

The estimate is a fixed-curvature, macroscopic model: the meniscus curvature $2/(r_p - t_c)$ is an input of Eqn (7), not
a consequence of the cylindrical wall alone, and no contact-angle, other meniscus-shape or metastability correction is
included. It estimates the equilibrium gas–liquid transition. In open-ended pores condensation on the adsorption branch
can be delayed by metastability of the adsorbed multilayer, so that branch is not in thermodynamic equilibrium and its
observed condensation pressure is not what the estimate describes. For narrow mesopores, of pore diameter below about
10 nm, Kelvin-based procedures such as BJH were observed to underestimate the pore size by about 20–30%.

The bounds and the monotonicity in the effective radius, and the failure of monotonicity in $r_p$, are derived in
the Expansion; the report does not state them. The report gives Eqn (7), its combination with a thickness curve and
the underestimate of narrow mesopore sizes in Section 7.2, and the delayed condensation from metastability of the
adsorbed multilayer in Section 4.3.1.
Section 7.2 also describes Eqn (7) as the shift of the gas–liquid phase transition of a confined fluid from bulk
coexistence and calls its concepts macroscopic; the fixed curvature, the missing corrections and the implicit form
with a thickness curve are read off Eqn (7).

## Context

Graduate level. Kelvin-type analysis underlies the classical mesopore size distributions of porous solids, including mesoporous frameworks used for water capture.

## Depends on

None.

## Proof depends on

None.

## Expansion

The bounds follow from the negative right side; the monotonicity is that of $-c/x$ in $x = r_p - t_c > 0$ with
$c = 2\gamma V_m/(RT) > 0$. The estimate depends on $r_p$ and $t_c$ only through $r_p - t_c$, so a wider pore with a thicker
film can condense at a lower pressure: $(r_p, t_c) = (4, 3)$ gives $r_p - t_c = 1$ and
$\ln(p/p^\circ) = -c$, below the value $-c/2$ for $(r_p, t_c) = (3, 1)$, where $r_p - t_c = 2$.

## Sources

- M. Thommes, K. Kaneko, A. V. Neimark, J. P. Olivier, F. Rodriguez-Reinoso, J. Rouquerol and K. S. W. Sing, "Physisorption of gases, with special reference to the evaluation of surface area and pore size distribution (IUPAC Technical Report)", *Pure and Applied Chemistry* 87, 1051–1069 (2015), [doi.org](https://doi.org/10.1515/pac-2014-1117), Section 7.2, Eqn (7), $\ln(p/p^0) = -2\gamma V_m/(RT(r_p - t_c))$ with $t_c$ "the
  thickness of the adsorbed multilayer film, which is formed prior to pore condensation", the combination with a $t$-curve,
  and the observation on model mesoporous sieves that "for pore diameter < ∼ 10 nm the pore size will be underestimated by
  ∼ 20–30 %"; Section 4.3.1 for delayed condensation from metastability of the adsorbed multilayer in open-ended pores,
  which leaves the adsorption branch out of thermodynamic equilibrium.
