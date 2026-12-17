# Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius

Model a blood vessel as a uniform horizontal circular tube of length $L > 0$ and radius $r > 0$ carrying a fluid of
viscosity $\mu > 0$ in laminar Poiseuille flow. Its inlet-minus-outlet pressure drop $\Delta p$ at the signed volumetric
flow $Q$ obeys
[Poiseuille's law](../../../Physics/fluid-mechanics/pipe-and-channel-flow/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md),
$\Delta p = 8 \mu L Q / (\pi r^4)$.
The **resistance** of the tube is the ratio

$$R(r) = \frac{\Delta p}{Q} = \frac{8 \mu L}{\pi r^4} \qquad (Q \ne 0).$$

Then for every $k > 0$, with $\mu$ and $L$ fixed,

$$R(k r) = k^{-4} R(r),$$

and at a fixed pressure drop the flow scales as $Q(k r) = k^{4} Q(r)$: a flow $Q'$ through the tube of radius $k r$ gives
the same pressure drop as a flow $Q$ through the tube of radius $r$ if and only if $Q' = k^{4} Q$. In particular halving
the radius multiplies the resistance by $16$, and doubling it divides the resistance by $16$.

This scaling law concerns the idealized tube model, not the measured resistance of an individual vessel.

## Expansion

Statement prerequisites:

- [Pump power and the Poiseuille pipe law](../../../Physics/fluid-mechanics/pipe-and-channel-flow/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md), for Poiseuille's law as a constitutive law

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 20.2, Blood Flow, Blood Pressure, and Resistance, "Variables Affecting Blood Flow and Blood Pressure" (Poiseuille's equation and the paragraphs on viscosity, vessel length and vessel diameter; flow π ΔP r⁴/(8ηλ); resistance inversely proportional to r⁴; constriction to half the radius increases resistance 16 times, dilation to twice the radius decreases it to 1/16), <https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance>.
