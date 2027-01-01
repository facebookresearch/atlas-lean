# Health Science and Technology

How does a physiological quantity become a number on a device, and what evidence makes that number useful? This four-year quantitative route follows a measurement from its biological meaning through sensing, modeling and evaluation. It starts with algebra, units and graphs; calculus and probability enter when the questions require them. Each semester ends with an assignment that can be done from the linked pages and published data, without collecting patient data.

## Year 1: quantities and living systems

**1. Chemistry and quantitative reasoning.** Start with [molarity](../../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/molarity.md) and [conservation under dilution](../../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/molarity-mul-volume-eq-of-amount-eq.md). Then read [adenylate energy charge](../../../biochemistry/metabolism-and-bioenergetics/adenylate-energy-charge.md). Assignment: double the volume of a sample without changing the amounts of ATP, ADP or AMP. Track the units and predict which concentrations change and which ratio does not.

**2. Human physiology and mass balance.** Use [cardiac output](../../circulation/cardiac-output.md), [minute and alveolar ventilation](../../respiration/minute-and-alveolar-ventilation.md) and [oxygen content of blood](../../respiration/oxygen-content-of-blood.md) to distinguish volume, flow, fraction and content. Assignment: compare a 0.50 L breath at 12 breaths/min with a 0.25 L breath at 24 breaths/min. With a fixed 0.15 L dead space per breath, both give 6 L/min total ventilation. Explain why their alveolar ventilations are 4.2 and 2.4 L/min instead.

## Year 2: mechanics, sensors and signals

**3. Biomechanics and transduction.** Follow [muscle shortening under load](../../../../Physics/classical-mechanics/particles-and-oscillations/power-of-a-muscle-under-hill-s-law/hill-velocity.md) and [strain from an affine gauge calibration](../../../../Physics/quantities-and-measurement/strain-gauge-calibration-and-its-covariance/gauge-strain.md). Plot force against shortening velocity. For a separate strain measurement, invert the voltage calibration and show why an unknown offset makes a single voltage insufficient even when gain is known.

**4. Pulmonary measurement.** Read [forced expiratory volumes](forced-expiratory-volumes.md), the [session ratio](session-spirometry-ratio.md) and [spirometry repeatability](spirometry-repeatability.md), in that order. Assignment: assume the device has flagged both volume readings on each of two maneuvers as acceptable for an adult. Choose example volumes so that the largest one-second volume and the largest vital capacity come from different traces. Report the session ratio and check repeatability separately for each quantity; do not interpret either as a diagnosis.

## Year 3: imaging, transport and models

**5. Diagnostic imaging.** Compare [pulse-echo depth](pulse-echo-depth.md) and [acoustic interface reflectance](acoustic-interface-reflectance.md) with [monochromatic CT attenuation](../../../../Physics/tomographic-imaging/monochromatic-ct-attenuation/attenuation-log-ratio.md). An echo delay estimates path length; an intensity contrast at an interface depends on impedance; a transmitted X-ray intensity sums attenuation along a ray. Draw the three forward models and name an assumption that breaks each inversion. Test the CT assumption with the [two-energy counterexample](../../../../Physics/tomographic-imaging/monochromatic-ct-attenuation/mixture-log-ne-mean.md).

**6. Biomaterials and pharmacokinetics.** Compare [free diffusion of a sphere](../../../biochemistry/biomaterials-and-transport/solute-transport-in-gels-and-tissue/stokes-einstein-diffusivity-of-a-sphere.md) with [one-compartment concentration decay](../../../pharmacokinetics/one-compartment-linear-pharmacokinetics/concentration-bolus.md) and [model half-life](../../../pharmacokinetics/one-compartment-linear-pharmacokinetics/half-life-elim-rate.md). Assignment: with the other parameters fixed and positive, double the sphere radius in the first model and the clearance in the second. Both diffusivity and half-life halve, but for different physical reasons. Explain what each model can predict and why neither calculation is a dosing recommendation.

## Year 4: evidence and design

**7. Diagnostic and causal evidence.** Work through [predictive value at two prevalences](../../../../Probability/bayesian-statistics/predictive-values-of-diagnostic-tests/diagnostic-ppv-prevalence-example.md), then [identification under complete randomization](../../../../Probability/nonparametric-survival/the-complete-randomization-assignment-law/randomized-experiments/ate-is-identified-by-complete-randomizat.md). Assignment: make two 400-person tables with the same sensitivity and specificity but different prevalences. Explain why neither table answers whether using the test improves outcomes. Specify a treatment comparison, an outcome and an assignment mechanism that address that different question.

**8. Capstone: can two flow meters be used interchangeably?** Use the [paired-device difference plot](paired-device-differences.md) and [limits of agreement](device-agreement-limits.md). In [Bland and Altman, Table 1](https://www-users.york.ac.uk/~mb55/meas/ba.pdf), first reproduce the published comparison using the **first** Wright and first mini-Wright reading for each of the 17 subjects. Then analyze the **second** Wright and second mini-Wright readings as a separate set of 17 pairs. Do not pool both sets as 34 independent subjects. These are peak flows (L/min), not spirometric volumes (L). Define the difference as Wright minus mini-Wright. Before examining the second readings, record a maximum tolerable discrepancy and justify it for a hypothetical engineering use. Distinguish the quantity the meter senses from forced expiratory volume: a peak rate alone does not tell you the volume expired over one second.

Use the worked first-reading comparison to check your method: subject 1 gives (503, −18) L/min. For the **second-reading assessment**, submit a 17-point difference-versus-mean plot, the mean difference, the sample standard deviation and the estimated limits. Explain whether the plot supports constant bias and spread. Compare both endpoints with the tolerance you recorded, explain why a small mean difference is insufficient, and state why this illustrative convenience sample cannot certify a device for a patient population.
- [Forced expiratory volumes from a volume–time trace](forced-expiratory-volumes.md)

- [The reported FEV₁/FVC ratio of a spirometry session](session-spirometry-ratio.md)

- [A difference-versus-mean plot for two clinical devices](paired-device-differences.md)

- [Estimated limits of agreement for paired devices](device-agreement-limits.md)

- [The reflectance vanishes exactly at an impedance match](intensity-reflectance-eq-zero-iff.md)

- [The reflectance of positive impedances is a fraction below one](intensity-reflectance-mem-ico.md)

- [Matched impedances reflect nothing](intensity-reflectance-self.md)
