# Feedback in the hypothalamic–pituitary–adrenal axis

This node covers the hypothalamic–pituitary–adrenal (HPA) axis as an endocrine loop. The paraventricular nucleus of the
hypothalamus releases corticotropin-releasing hormone (CRH) into the pituitary portal circulation; CRH stimulates
corticotroph cells of the anterior pituitary to release adrenocorticotropic hormone (ACTH); and ACTH stimulates the
adrenal cortex to synthesize and secrete glucocorticoids, cortisol in humans. Glucocorticoids feed back to inhibit
the release of ACTH from the pituitary and of CRH from the hypothalamus, a negative feedback loop.

The negative arrows do not by themselves give the axis's time course. Glucocorticoid levels follow a circadian rhythm,
which the suprachiasmatic nucleus imposes through its input to the hypothalamus, and an ultradian rhythm of discrete
pulses. In the mathematical model of Walker, Terry and Lightman, the pituitary–adrenal part of the loop, with a delay in
the glucocorticoid response to ACTH, produces such pulses under a constant CRH drive for some combinations of drive and delay, and
constant levels for others; the pulses there come from the feedforward–feedback structure with delay, not from a pulse
generator, and the boundary between the two regimes is located numerically.

## Depends on

- [CRH, ACTH, cortisol and pituitary glucocorticoid receptor concentrations in the HPA feedback loop](mathematical-homeostasis/hpa-axis-models/hpa-axis-model-with-glucocorticoid-receptor-dynamics.md)
- [The delay between ACTH stimulation and cortisol synthesis in the integrate-and-fire model](mathematical-homeostasis/hpa-axis-models/integrate-and-fire-model-of-hpa-pulsatility.md)

## Proof depends on

## Expansion

A good expansion states the Walker–Terry–Lightman model as published: its delay differential equations for ACTH, the
glucocorticoid receptor and glucocorticoid, with their parameters, domains and the constant CRH input.

Two questions concern that system specifically:

- For each admissible constant CRH input, is there an equilibrium at which all three concentrations are positive?
- With the other parameters fixed at their published values, which pairs of constant CRH input and delay in the
  glucocorticoid response to ACTH give steady levels, and which give sustained pulses?

The numerically continued transition between steady and pulsatile responses is a computational finding of the paper
and becomes a theorem only with a proof in a cited source. Nothing in the expansion concerns the diagnosis or
treatment of any condition.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 17.2, Hormones, "Regulation of Hormone Secretion" (negative and positive feedback; the glucocorticoid loop of the hypothalamus, pituitary and adrenal glands as the example of negative feedback), <https://openstax.org/books/anatomy-and-physiology-2e/pages/17-2-hormones>.
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 17.6, The Adrenal Glands, "Adrenal Cortex" (the HPA axis: hypothalamic stimulation of ACTH release, ACTH stimulation of cortisol), <https://openstax.org/books/anatomy-and-physiology-2e/pages/17-6-the-adrenal-glands>.
- J. J. Walker, J. R. Terry and S. L. Lightman, "Origin of ultradian pulsatility in the hypothalamic–pituitary–adrenal axis", *Proceedings of the Royal Society B* 277(1688) (2010), 1627–1633, <https://doi.org/10.1098/rspb.2009.2148>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2871854/>, introduction, model and results (CRH, ACTH and glucocorticoid loop; circadian input from the suprachiasmatic nucleus; ultradian pulses of the pituitary–adrenal system under constant CRH drive for ranges of drive and delay).
