# Worked balance: from two purées to a dried product

Two fruit purées have different moisture reports. Mix the lots and remove a known mass of water. Can a product weigh less, contain exactly as much dry matter, and have a higher solids percentage? Keep kilograms in the component accounts until the last division.

## Put both lots on one basis

Take 60 kg of purée A at 75% moisture **wet basis** and 40 kg of purée B at 150% moisture **dry basis**. Treat these as exact lot compositions for the calculation. Lot A has 45 kg of water and 15 kg of dry solids. For B, $X=1.5$ means 1.5 kg of water per kilogram of solids: its 40 kg is $2.5S$, giving 16 kg of solids and 24 kg of water. Its wet-basis moisture is 60%, not 150%.

Mix with no material lost or transformed. Then remove **38 kg of water only**, with no other inflow, outflow or reaction. The idealized values below are masses in kilograms, not flow rates.

| Material | Dry solids (kg) | Water (kg) | Total (kg) |
| --- | ---: | ---: | ---: |
| Purée A | 15 | 45 | 60 |
| Purée B | 16 | 24 | 40 |
| Blend entering dryer | 31 | 69 | 100 |
| Water leaving dryer | 0 | 38 | 38 |
| Retained product | 31 | 31 | 62 |

Read the last three rows as **one input and two outputs**. The checks are $31=31+0$ for solids, $69=31+38$ for water, and $100=62+38$ in total. The solids fraction rises from 31/100 to 31/62, or **31% to 50%**, while the solids mass stays at 31 kg. The water-to-solids ratio falls from 69/31 to 1 kg/kg. The conditions for a strict rise hold: 31 kg of solids, positive water removal, and a nonempty final batch.

## Check the interpretation

- **Instrument:** suppose three independent determinations of apparent wet-basis moisture under the same conditions give 49%, 50% and 51%. Their mean is 50%. To compare it with the batch prediction, the portions must represent the product and the [assay assumptions](test-portion.md) must hold: all initial water leaves, nothing enters, and the non-water matrix is unchanged and retained. On those assumptions the measured mean agrees with the prediction. It passes a hypothetical inclusive 49%–51% simple-acceptance specification, but tells us nothing about which purée an assessor prefers.
- **Boundary:** replace the feed by 100 kg of pure water and remove the same 38 kg. The retained product is 62 kg of water and 0 kg of solids. The wet-basis solids fraction is zero both times, and the dry-basis moisture ratio has no physical denominator. If all 100 kg leaves, there is no final sample on which to report a fraction.
- **Process comparison:** in a steady continuous dryer, use flows on a common time basis rather than substituting these batch masses directly. For comparison, the [continuous-dryer water balance](../../../Physics/thermodynamics-and-heat-transfer/drying-and-evaporation/continuous-dryer-water-balance-and-humidity-ratio.md) equates the rate of water lost by the material to the rate gained by the air when dry-solid and dry-air flows are conserved, with no accumulation or other water stream. A flow ratio per unit dry solids needs a positive dry-solids flow, so it cannot describe pure water. A water balance alone gives no drying time.

## Depends on

- [Moisture and residue from a weighed food portion](test-portion.md)
- [Reporting and blending](basis-and-blending.md)
- [Water-only drying](water-only-drying.md)
- [Reading a food composition specification](quality-measurement.md)

## Proof depends on

None.

## Sources

- D. Seth, [Introduction to Material and Energy Balance](https://ebooks.inflibnet.ac.in/ftp02/chapter/introduction-to-material-and-energy-balance/), §3.5.2 for wet-basis fractions versus dry-basis ratios; §§3.4 and 3.6, Problem 1 for conserved dry solids and the water outlet in a continuous milk-drying balance. The batches and measurement readings here are illustrative, not reported experimental data.
- FAO, [Grain Storage Techniques, chapter 5](https://www.fao.org/4/t1838e/t1838e0u.htm), “Physical Properties of Grain: Moisture Content” and “Estimation of Drying Time,” equation (3), for the two bases and the water removed per fixed mass of dry material. “Air Properties,” Figure 5.4, accounts for moisture gained by air.
- NIST, [TN 1297, Appendix A.4, equation (A-4)](https://www.nist.gov/pml/nist-technical-note-1297/nist-tn-1297-appendix-law-propagation-uncertainty), and [JCGM 106:2012, §8.2.1](https://www.bipm.org/utils/common/documents/jcgm/JCGM_106_2012_E.pdf), for the measured mean and its simple-acceptance comparison.
