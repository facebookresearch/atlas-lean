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

Both positivity conditions are required: the denominator of the differential form vanishes when the incident flux vanishes and when the absorbance does. The integral yield is the absorbed-flux-weighted average of the differential yield over the measurement, and the two coincide when the differential yield is constant; a constant absorbed flux alone does not make them equal. The term applies strictly to monochromatic excitation.

For fixed sample volume $V>0$ (m³), write $c=x/V$ for the amount concentration of the events and $C=N/V$ for their number concentration, where $N$ counts the events. Dividing both rates by $V$ leaves their ratio unchanged: $\mathrm dc/\mathrm dt$ and the absorbed photon rate per volume both have units $\mathrm{mol\,m^{-3}\,s^{-1}}$. For $\mathrm dC/\mathrm dt$, use the number basis for both rates ($\mathrm{m^{-3}\,s^{-1}}$).

Note 1 of the IUPAC quantum-yield entry instead names the absorbed *spectral* photon flux density as the denominator. If $q^0_{n,\mathrm p,\lambda}(\lambda)$ denotes the incident photon flux per unit wavelength on the amount basis, the absorbed density is $q^0_{n,\mathrm p,\lambda}(\lambda)[1-10^{-A(\lambda)}]/V$. Its SI unit is $\mathrm{mol\,s^{-1}\,m^{-4}}$: it is per unit wavelength as well as per unit volume. Using it directly to divide a rate in $\mathrm{mol\,m^{-3}\,s^{-1}}$ would leave a length. Following §1.4 of the glossary, the absorbed photon rate per volume measured over an excitation band with wavelength endpoints $0<\lambda_1<\lambda_2$ is

$$
\frac{1}{V}\int_{\lambda_1}^{\lambda_2}q^0_{n,\mathrm p,\lambda}(\lambda)\big[1-10^{-A(\lambda)}\big]\,\mathrm d\lambda .
$$

This integral, in $\mathrm{mol\,m^{-3}\,s^{-1}}$, converts a spectral density into a band rate. It does not define a quantum yield for polychromatic excitation.

The yields of a complete set of mutually exclusive decay channels of one excited state sum to $1$ *per excited state prepared*. Per absorbed photon, they sum to the yield with which that state is formed.

## Depends on

- [Beer–Lambert law and additivity of absorbance](../../../Biology/biochemistry/molecular-foundations/biomolecular-measurement/beer-lambert-law.md)

## Proof depends on

None.

## Expansion

A formal development takes an incident photon flux, an absorbance and an event-counting process, defines the integral and differential yields by the displays with the positivity hypotheses, and proves that the integral yield is the absorbed-flux-weighted mean of the differential yield, with equality under a constant differential yield. The channel-sum statement is the branching identity of this chapter and stays on its own page.

## Context

Undergraduate foundation. The efficiency measure for the emitters of this chapter: the photoluminescence quantum yield entering the emission cross-section and the delayed-fluorescence analysis is this quantity with emitted photons as the events.

## Sources

- Silvia E. Braslavsky, *Glossary of terms used in photochemistry, 3rd edition (IUPAC Recommendations 2006)*, Pure and Applied Chemistry 79 (2007) 293–465. DOI [10.1351/pac200779030293](https://doi.org/10.1351/pac200779030293) (readable copy: [publications.iupac.org](https://publications.iupac.org/pac/pdf/2007/pdf/7903x0293.pdf)), entry “quantum yield, $\Phi$”, pp. 406–407, with the integral and differential definitions, Note 1, which restricts the term to monochromatic excitation and, for a differential yield in which $x$ is a number concentration ($C = N/V$) or an amount concentration ($c$), puts the absorbed spectral photon flux density on the number or amount basis in the denominator, and Note 2 on photophysical processes; the entry “absorbed (spectral) photon flux density”, p. 297, defined per time interval, per wavelength interval and per volume $V$, with its units (amount basis $\mathrm{mol\,s^{-1}\,m^{-4}}$, common unit einstein $\mathrm{s^{-1}\,cm^{-3}\,nm^{-1}}$; number basis $\mathrm{s^{-1}\,m^{-4}}$), the expression of its Note 1 and its Note 2 on use in the denominator of a differential quantum yield with numerator $\mathrm{d}C/\mathrm{d}t$ or $\mathrm{d}c/\mathrm{d}t$, and its table rows, p. 442, with notes 3 and 4 (common units), p. 456; §1.4, p. 296, which gives a photonic quantity over a wavelength range $\lambda_1$ to $\lambda_2$ as the integral of the corresponding spectral photonic quantity; the entry “einstein”, p. 328; and the table of symbols, rows “quantum yield” (unit 1) and “photon flux, amount basis” ($q_{n,\mathrm{p}} = q_{\mathrm{p}}/N_{\mathrm{A}}$, unit $\mathrm{mol\,s^{-1}}$), p. 451, with note 28 (common unit einstein $\mathrm{s}^{-1}$), p. 458.
