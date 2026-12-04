# Equal displacement, different centers of gravity

A waterline on a hull of known shape and orientation can tell you the total mass in water of known density, but not where that mass sits. Moving the same centered payload vertically changes the first moment of mass but not the volume of water required for flotation.

Let a rigid watertight hull of mass $M>0$ carry a fixed payload of mass $m>0$. Compare two upright, level, freely floating equilibria in still water of the same uniform density $\rho>0$, with uniform gravity $g>0$ and no forces other than weight and hydrostatic buoyancy. Measure heights from the same hull-fixed baseline. For loading $j$ equal to A or B, let $V_j$ be the submerged exterior volume and $z_{G,j}$ the height of the combined hull and payload center of gravity above that baseline. The empty hull's center of gravity has height $z_h$; the payload's center of mass is at height $z_a$ in loading A and $z_b$ in loading B, with $z_a\ne z_b$. Then

$$
V_A=V_B=\frac{M+m}{\rho}, \qquad z_{G,B}-z_{G,A}=\frac{m}{M+m}(z_b-z_a)\ne 0.
$$

## Why it works

Apply the floating mass balance separately to the two equal totals. In uniform gravity, replace each component by its mass at its own center of mass when taking the first moment: $z_{G,j}=(Mz_h+mz_j)/(M+m)$, where $z_j$ here denotes the height of the payload in state $j$. This is also the height of the center of gravity. Subtract the two means. Vertical force balance fixes only the volume; the equilibrium assumption is not a stability criterion.

## Worked comparison: a toy ferry

These are **illustrative inputs**, not observations. The box is symmetric fore-and-aft and port-to-starboard, with vertical sides, length 40 cm, beam 20 cm and height 12 cm. Take $\rho=1.00$ kg/L. The empty model has mass 2.40 kg and center of gravity 4 cm above the bottom. Attach a 0.80 kg payload on the vertical through the center of the waterplane, with its center either 2 or 10 cm above the bottom. The empty center lies on that same vertical. Thus weight and buoyancy are collinear in the upright configuration in all three cases.

| Loading | Total mass (kg) | Displaced volume (L) | Draft (cm) | Center of gravity above bottom (cm) |
| --- | ---: | ---: | ---: | ---: |
| Empty | 2.40 | 2.40 | 3.00 | 4.00 |
| A: low payload | 3.20 | 3.20 | 4.00 | 3.50 |
| B: high payload | 3.20 | 3.20 | 4.00 | 5.50 |

**Check the comparisons.** Empty to A: adding 0.80 kg displaces another 0.80 L. Spread 800 cubic centimeters over the 800-square-centimeter waterplane: draft increases by 1 cm. Both loaded drafts are below the 12 cm top. A to B: moving the payload up 8 cm at fixed total mass changes the center of gravity by $(0.80/3.20)\times 8=2$ cm, with no change in displacement. Directly, the low center is $(2.40\times4+0.80\times2)/3.20=3.50$ cm. Equal displacement is not equal mass distribution. Neither case has been shown stable or seaworthy.

## Depends on

- [Displacement change between loadings](displacement-change-between-loadings.md)
- [Mass-weighted center of mass](../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md)

## Proof depends on

- [Displacement change between loadings](displacement-change-between-loadings.md)
- [Mass-weighted center of mass](../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md)

## Sources

- S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, [§9.6, “Center of Mass,” Eq. (9.29)](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass) and [§12.1, “Conditions for Static Equilibrium,” discussion of the center of gravity](https://openstax.org/books/university-physics-volume-1/pages/12-1-conditions-for-static-equilibrium).
- R. Fitzpatrick, *Fluid Mechanics*, [“Equilibrium of Floating Bodies,” Eqs. (2.14)–(2.15) and the following force and torque balances](https://farside.ph.utexas.edu/teaching/336L/Fluidhtml/node27.html), for equal weights and the common vertical line of action. The box dimensions and loadings instantiate these relations; they are not textbook measurements.
