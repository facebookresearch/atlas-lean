# Oxygen–hemoglobin dissociation curve

This node covers the oxygen–hemoglobin dissociation curve, an empirical relation. The **saturation** $S_{O_2}$ of
blood is the fraction of hemoglobin's oxygen-binding sites that carry oxygen, between $0$ and $1$; the curve gives it as
a function of the oxygen partial pressure $P_{O_2}$, at fixed pH, carbon dioxide tension, temperature and
2,3-bisphosphoglycerate (2,3-BPG). The curve is sigmoid, because binding is cooperative: hemoglobin has four subunits,
each with a heme, and each oxygen bound makes binding of the next easier. Its position is summarized by $P_{50}$, the
partial pressure at half saturation, about $27$ mmHg in adult blood under standard conditions; factors that raise
$P_{50}$ shift the curve to the right.

Saturation is not oxygen content: two bloods with equal saturation carry different amounts of oxygen when their
hemoglobin concentrations differ, as the [oxygen content of blood](oxygen-content-of-blood.md) makes precise.

## Depends on

- [Partial pressure of a mixture component](../../../Chemistry/chemical-thermodynamics/equations-of-state-of-gases/partial-pressure.md),
  for $P_{O_2}$: the partial pressure of oxygen in a gas mixture in equilibrium with the blood at the same temperature.
- [Oxygen content of blood](oxygen-content-of-blood.md), for the comparison of blood samples with different
  hemoglobin concentrations at the same $P_{O_2}$ and the same positive $S_{O_2}$.

## Proof depends on

## Expansion

A good expansion states a model of the curve and its hypotheses: either the phenomenological
[Hill response](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)
$S = P^n / (P_{50}^n + P^n)$ with $P_{50} > 0$ and a fitted coefficient $n$, valid over a stated range of
$P_{O_2}$, or the four-site [Adair binding polynomial](../../biochemistry/molecular-foundations/cooperativity-and-allostery/adair-binding-polynomial.md)
in the dissolved oxygen concentration, which [Henry's law](../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/README.md)
relates to $P_{O_2}$. Parameter values must come from a refereed fit. Results such as the monotonicity of the
saturation in $P_{O_2}$, or the effect of a change of $P_{50}$, are then statements about the model, not about blood
under all conditions.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 22.5, Transport of Gases, "Oxygen Transport in the Blood" and "Function of Hemoglobin" (cooperative binding of four subunits; the dissociation curve; effects of temperature, 2,3-BPG and pH), <https://openstax.org/books/anatomy-and-physiology-2e/pages/22-5-transport-of-gases>.
- S. Arora and P. Tantia, "Physiology of oxygen transport and its determinants in intensive care unit", *Indian Journal of Critical Care Medicine* 23(Suppl 3) (2019), S172–S177, <https://doi.org/10.5005/jp-journals-10071-23246>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6785823/>, section "Arterial oxygen content" (sigmoid curve of saturation against partial pressure; $P_{50}$ about $27$ mmHg in adults; shifts with $P_{aCO_2}$, pH, temperature and 2,3-DPG).
- S. Arora and P. Tantia, "Physiology of Oxygen Transport and its Determinants in Intensive Care Unit", *Indian Journal of Critical Care Medicine* 23(Suppl 3) (2019), S172–S177, PMC6785823.1, the section on oxygen dissolved in plasma (oxygen tension in blood) and the section on oxygen binding to hemoglobin, paragraphs 2–3 (cooperative binding and the definition of $P_{50}$).
- J.-A. Collins et al., "Relating oxygen partial pressure, saturation and content: the haemoglobin–oxygen dissociation curve", *Breathe* 11(3) (2015), 194–201, PMC4666443.1, the section explaining saturation and partial pressure (site occupancy and the gas phase in equilibrium with blood) and the caption of Figure 2 in the section on anaemia (the same saturation curve but different oxygen contents at two hemoglobin concentrations, neglecting dissolved oxygen).
