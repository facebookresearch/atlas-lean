# Decadic absorbance

The decadic absorbance $A_{10} = -\lg(1 - \alpha_i)$ is a dimensionless readout computed from the internal absorptance of a sample; with scattering and luminescence neglected it equals $-\lg \tau_i = \lg(P_0/P_{\mathrm{tr}})$.

Let a beam of radiant power $P_0 > 0$ (W) fall on a sample, and let the internal absorptance $\alpha_i$ be the
fraction of $P_0$ absorbed inside the sample, defined to exclude surface effects and effects of the cuvette such as
reflection losses, with $0\leq\alpha_i<1$. The (decadic) absorbance of the sample is

$$
A_{10} = -\lg(1 - \alpha_i) ,
$$

a dimensionless quantity (SI unit 1), and its napierian absorbance is $A_e = -\ln(1 - \alpha_i)$. When scattering and
luminescence can be neglected, the internal transmittance $\tau_i = P_{\mathrm{tr}}/P_0$, with $P_{\mathrm{tr}} > 0$ the
transmitted power corrected in the same way, satisfies $\tau_i + \alpha_i = 1$, so that

$$
A_{10} = -\lg \tau_i = \lg\frac{P_0}{P_{\mathrm{tr}}} , \qquad A_e = -\ln \tau_i .
$$

All of these may be taken at each wavenumber across a spectrum.

Here $\lg$ is the base-ten logarithm, $\ln$ the natural logarithm, and both power readings use the same unit. With no absorption the readout is zero; complete absorption has no finite logarithmic readout.

## Remarks

The absorbance is computed exactly from measured powers; it says nothing about how the absorbance depends on the amount
of absorber. That dependence is a model, the [Beer–Lambert law](../../Biology/biochemistry/molecular-foundations/biomolecular-measurement/beer-lambert-law.md). In practice the absorbance is
measured as the logarithm of the ratio of the power transmitted through a reference cell holding the solvent only to
that transmitted through the sample cell, and it has an absolute meaning only after corrections for reflections,
scattering and luminescence.

## Context

Undergraduate level. Absorbance readings of standards and samples are the responses of a spectrophotometric calibration.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. R. Cohen, T. Cvitaš, J. G. Frey, B. Holmström, K. Kuchitsu, R. Marquardt, I. Mills, F. Pavese, M. Quack, J. Stohner, H. L. Strauss, M. Takami and A. J. Thor, *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd edition, RSC Publishing (2007), Section 2.7, p. 36: the table rows for transmittance $\tau = P_{\mathrm{tr}}/P_0$, absorptance $\alpha = P_{\mathrm{abs}}/P_0$, (decadic) absorbance $A_{10} = -\lg(1 - \alpha_i)$ and napierian absorbance $A_e = -\ln(1 - \alpha_i)$, all of SI unit 1; note 17 (internal quantities exclude surface and cuvette effects, $\tau_i + \alpha_i = 1$ if scattering and luminescence can be neglected, hence $A_e = -\ln \tau_i$ and $A_{10} = -\lg \tau_i$); note 18 (the quantities as functions of wavenumber); note 19, pp. 36–37 (corrections for reflections, scattering and luminescence, and measurement against a reference cell with solvent only).
