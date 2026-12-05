# Quantum yield of a photophysical process

The quantum yield of a process counts its events per photon absorbed by the system. It is the dimensionless efficiency against which emission, reaction and energy transfer are reported.

For monochromatic excitation at wavelength $\lambda$, the integral quantum yield over a measurement interval is

$$
\Phi(\lambda) = \frac{\text{number of events}}{\text{number of photons absorbed}} ,
$$

both counted on the same basis, as numbers of entities or as amounts of substance, and defined when the number of absorbed photons is positive; the events may be those of a photophysical process, such as intersystem crossing, fluorescence or phosphorescence, and for a photochemical reaction they are the amount of reactant consumed or product formed. $\Phi$ is dimensionless (SI unit 1). The differential quantum yield is

$$
\Phi(\lambda) = \frac{\mathrm{d}x/\mathrm{d}t}{q^{0}_{n,\mathrm{p}}\big[1 - 10^{-A(\lambda)}\big]} ,
$$

where $t$ is time in seconds and $x$ is the amount of specified events in mol, so $\mathrm{d}x/\mathrm{d}t$ is in mol/s; $q^{0}_{n,\mathrm{p}} > 0$ the incident photon flux on an amount basis, the amount of photons incident per time interval before absorption (SI unit $\mathrm{mol\,s^{-1}}$, commonly einstein $\mathrm{s}^{-1}$, an einstein being a mole of photons), and $A(\lambda) > 0$ the absorbance at the excitation wavelength, so that the bracket is the absorbed fraction and the denominator, the absorbed flux, is positive.

Both positivity conditions are required: the denominator of the differential form vanishes when the incident flux vanishes and when the absorbance does. The integral yield is the absorbed-flux-weighted average of the differential yield over the measurement, and the two coincide when the differential yield is constant; a constant absorbed flux alone does not make them equal. Strictly, the yield is defined for monochromatic excitation. If the numerator instead measures an event rate per unit volume in a fixed sample volume, divide the absorbed photon rate by the same volume and use the same counting basis. Both rates then have units $\mathrm{mol\,m^{-3}\,s^{-1}}$ (amount basis) or $\mathrm{m^{-3}\,s^{-1}}$ (number basis); their ratio is unchanged. A rate per unit wavelength cannot directly divide an event rate integrated over wavelength. The yields of a complete set of mutually exclusive decay channels of one excited state sum to $1$ *per excited state prepared*; per absorbed photon they sum to the yield with which that state is formed.

## Depends on

- [Beer–Lambert law and additivity of absorbance](../../../Biology/biochemistry/molecular-foundations/biomolecular-measurement/beer-lambert-law.md)

## Proof depends on

None.

## Expansion

A formal development takes an incident photon flux, an absorbance and an event-counting process, defines the integral and differential yields by the displays with the positivity hypotheses, and proves that the integral yield is the absorbed-flux-weighted mean of the differential yield, with equality under a constant differential yield. The channel-sum statement is the branching identity of this chapter and stays on its own page.

## Context

Undergraduate foundation. The efficiency measure for the emitters of this chapter: the photoluminescence quantum yield entering the emission cross-section and the delayed-fluorescence analysis is this quantity with emitted photons as the events.

## Sources

- Silvia E. Braslavsky, *Glossary of terms used in photochemistry, 3rd edition (IUPAC Recommendations 2006)*, Pure and Applied Chemistry 79 (2007) 293–465. DOI [10.1351/pac200779030293](https://doi.org/10.1351/pac200779030293) (readable copy: [publications.iupac.org](https://publications.iupac.org/pac/pdf/2007/pdf/7903x0293.pdf)), entry “quantum yield, $\Phi$”, pp. 406–407, with the integral and differential definitions, Note 1 on monochromatic excitation and matching the number or amount basis (the per-volume form above follows by dividing both rates by the same fixed volume), and Note 2 on photophysical processes; the entry “einstein”, p. 328; and the table of symbols, rows “quantum yield” (unit 1) and “photon flux, amount basis” ($q_{n,\mathrm{p}} = q_{\mathrm{p}}/N_{\mathrm{A}}$, unit $\mathrm{mol\,s^{-1}}$), p. 451, with note 28 (common unit einstein $\mathrm{s}^{-1}$), p. 458.
