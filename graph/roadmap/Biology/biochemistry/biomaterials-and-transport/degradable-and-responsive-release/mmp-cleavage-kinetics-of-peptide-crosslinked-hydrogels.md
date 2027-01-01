# MMP cleavage kinetics of peptide-crosslinked hydrogels (empirical)

For MMP-1 acting on synthetic peptide substrates, Lutolf and co-workers measured Michaelis–Menten constants in soluble form and turnover numbers in PEG gels; the more sensitive of the two crosslinker substrates studied had a turnover number about three times that of the less sensitive one in soluble form.

Findings (empirical, in vitro enzyme kinetics with MMP-1). Selected rows of their Table 1:

| Substrate (form) | $k_{cat}$ (s⁻¹) | $K_m$ (µM) | $k_{cat}/K_m$ (M⁻¹ s⁻¹) |
| --- | --- | --- | --- |
| MMP(W), soluble peptide substrate | 0.54 ± 0.11 * | 620 ± 160 * | 870 ± 170 * |
| MMP(W)x, soluble crosslinker substrate (more sensitive) | 0.51 ± 0.10 * | 290 ± 30 * | 1,760 ± 280 * |
| MMP(A)x, soluble crosslinker substrate (less sensitive) | 0.17 ± 0.03 † | 430 ± 90 † | 400 ± 80 † |
| 4-arm PEG gel crosslinked with MMP(W)x | 1.21 | not determined | not determined |
| 4-arm PEG gel crosslinked with MMP(A)x | 0.40 | not determined | not determined |

Labels are the study's substrate identifiers (sequences in the source's Table 1 footnote). \* standard deviation, $n = 3$; † estimated from the largest relative error of the first two rows. Separately, primary human fibroblasts invaded the gels proteolytically in vitro, at rates depending on substrate activity, adhesion-ligand concentration and crosslink density, and gels delivering a specified dose of recombinant BMP-2 to critical-size rat cranial defects were infiltrated and remodeled into bony tissue within four weeks.

## Context

Graduate biomaterials. At substrate concentrations well below $K_m$, the Michaelis–Menten rate is governed by $k_{cat}/K_m$, not by $k_{cat}$ alone. These constants describe enzyme–substrate turnover; how fast a gel degrades or releases a payload also depends on enzyme transport into the network and on how many crosslinks must break before the network loses connectivity, which the measurements do not give. Li and Mooney cite MMP-cleavable oligopeptide crosslinks as a route to cell-responsive release. MMP-1 data do not predict MMP-2/9 kinetics.

## Depends on

The following is a conceptual prerequisite (the rate law used to analyse the assay), not a derivation of the data:

- [Michaelis–Menten rate](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Proof depends on

None.

## Expansion

A mathematical page would couple Michaelis–Menten cleavage of crosslinks with enzyme diffusion into the gel and with a connectivity criterion (reverse gelation as the intact-crosslink fraction falls below the gel point of the [branching model](../network-formation-and-swelling/gel-point-of-a-branching-polymerization.md)); each assumption (enzyme not depleted, uniform cleavage, mean-field connectivity) needs a separate statement. The case without enzyme transport, with uniform cleavage by a constant enzyme concentration, is on the page [Reverse-gelation time under Michaelis–Menten cleavage of crosslinks](reverse-gelation-time-under-michaelis-menten-cleavage-of-crosslinks.md).

## Sources

- M. P. Lutolf, J. L. Lauer-Fields, H. G. Schmoekel, A. T. Metters, F. E. Weber, G. B. Fields and J. A. Hubbell, "Synthetic matrix metalloproteinase-sensitive hydrogels for the conduction of tissue regeneration: Engineering cell-invasion characteristics", Proceedings of the National Academy of Sciences USA 100, 5413–5418 (2003), <https://doi.org/10.1073/pnas.0737381100>; publisher full text read: Abstract; Methods subsection "Determination of Degradation Kinetics of Soluble Peptides by MMP-1 Using Michaelis–Menten Analysis"; Table 1 and its footnotes
- J. Li and D. J. Mooney, "Designing hydrogels for controlled drug delivery", Nature Reviews Materials 1, 16071 (2016), <https://doi.org/10.1038/natrevmats.2016.71>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5898614/>: section on degradation-controlled release (MMP-cleavable peptide bonds)
