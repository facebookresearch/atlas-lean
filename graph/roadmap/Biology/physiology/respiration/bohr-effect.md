# Bohr effect

This node covers the Bohr effect, an empirical property of hemoglobin. With temperature and 2,3-bisphosphoglycerate
held fixed, a lower blood pH lowers hemoglobin's affinity for oxygen and promotes its dissociation, shifting the
[oxygen–hemoglobin dissociation curve](oxygen-hemoglobin-dissociation-curve.md) to the right (a higher $P_{50}$), and
a higher pH does the reverse. Carbon dioxide can lower pH through carbonic acid, contributing to this shift; the carbon
dioxide tension and pH must both be specified when comparing curves. At a given oxygen partial pressure a right shift
lowers saturation and favors oxygen unloading in active tissues.

The effect concerns the influence of pH and carbon dioxide on oxygen binding at fixed other factors; temperature and
2,3-BPG shift the curve too, but those shifts are separate effects. The converse coupling, by which the oxygenation of
hemoglobin changes how much carbon dioxide blood carries, is a different effect and is not stated here.

## Depends on

- [Oxygen–hemoglobin dissociation curve](oxygen-hemoglobin-dissociation-curve.md), for the curve and $P_{50}$
- [Bicarbonate buffer of blood](bicarbonate-buffer-of-blood.md), for the carbonic acid equilibrium linking carbon dioxide tension to blood pH

## Proof depends on

## Expansion

A good expansion states the effect within a model of the curve: a family $S(P; \mathrm{pH}) = h(P / P_{50}(\mathrm{pH}))$
with $h$ strictly increasing and $P_{50} > 0$ a strictly decreasing function of pH over a stated range, at fixed temperature, carbon dioxide tension and 2,3-BPG.
Its derived page would show that at every fixed $P > 0$ the saturation is lower at the lower pH. The direction and
range of the dependence of $P_{50}$ on pH, and any quantitative coefficient, must come from refereed measurements.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 22.5, Transport of Gases, "Function of Hemoglobin" (lower pH promotes oxygen dissociation, higher pH inhibits it; carbon dioxide lowers pH through carbonic acid; temperature and 2,3-BPG as further factors), <https://openstax.org/books/anatomy-and-physiology-2e/pages/22-5-transport-of-gases>.
- S. Arora and P. Tantia, "Physiology of oxygen transport and its determinants in intensive care unit", *Indian Journal of Critical Care Medicine* 23(Suppl 3) (2019), S172–S177, <https://doi.org/10.5005/jp-journals-10071-23246>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6785823/>, section "Arterial oxygen content" (rightward and leftward shifts of the curve with $P_{aCO_2}$, pH, temperature and 2,3-DPG; $P_{50}$ as the measure of a shift).
- T. Habib, A. Nair, S. Murphy, H. Saeed and N. Ishaya, "Mastering blood gas interpretation: A practical guide for primary care providers", *South African Family Practice* 67(1) (2025), 6058, Equation 1 and the following paragraph (arterial pH in terms of bicarbonate concentration and carbon dioxide partial pressure; the $pK_a$ of carbonic acid), [Europe PMC full text](https://www.ebi.ac.uk/europepmc/webservices/rest/PMC12067511/fullTextXML).
