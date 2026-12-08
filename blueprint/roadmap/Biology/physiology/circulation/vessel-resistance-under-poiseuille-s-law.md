# Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius

Model a blood vessel as a rigid, straight tube of circular cross-section, length $L > 0$ and radius $r > 0$, carrying a
Newtonian incompressible fluid of viscosity $\mu > 0$ in steady laminar flow, and take
[Poiseuille's law](../../../Physics/fluid-mechanics/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md),
$\Delta p = 8 \mu L Q / (\pi r^4)$ between pressure drop $\Delta p$ and volumetric flow $Q$, as its constitutive law.
The **resistance** of the tube is the ratio

$$R(r) = \frac{\Delta p}{Q} = \frac{8 \mu L}{\pi r^4} \qquad (Q \ne 0).$$

Then for every $k > 0$, with $\mu$ and $L$ fixed,

$$R(k r) = k^{-4} R(r),$$

and at a fixed pressure drop the flow scales as $Q(k r) = k^{4} Q(r)$. In particular halving the radius multiplies the
resistance by $16$, and doubling it divides the resistance by $16$.

The statement is a scaling within the model. Blood is not Newtonian, vessels are distensible and branched, and arterial
flow is pulsatile, so the law describes how radius, length and viscosity enter resistance rather than the measured
resistance of a particular vessel.

## Expansion

Statement prerequisites:

- [Pump power and the Poiseuille pipe law](../../../Physics/fluid-mechanics/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md), for Poiseuille's law as a constitutive law

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 20.2, Blood Flow, Blood Pressure, and Resistance, "Variables Affecting Blood Flow and Blood Pressure" (Poiseuille's equation and the paragraphs on viscosity, vessel length and vessel diameter; flow π ΔP r⁴/(8ηλ); resistance inversely proportional to r⁴; constriction to half the radius increases resistance 16 times, dilation to twice the radius decreases it to 1/16), <https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance>.
