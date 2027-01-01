# Feedback in the ovarian and menstrual cycles

This node covers the hormonal feedback of the ovarian cycle. Gonadotropin-releasing hormone (GnRH) from the hypothalamus
stimulates the anterior pituitary to release follicle-stimulating hormone (FSH) and luteinizing hormone (LH); these
stimulate the growth of ovarian follicles and their production of estrogen. As the growing follicles raise plasma
estrogen, the estrogen acts as negative feedback on the hypothalamus and pituitary, lowering GnRH, LH and FSH.

The sign of estrogen feedback changes during a typical ovulatory cycle. The dominant follicle's high estrogen output
shifts the hypothalamic–pituitary response toward positive feedback and produces the LH surge, which triggers ovulation
(around day 14 in a schematic 28-day cycle) and luteinization of the remaining follicle into the corpus luteum. The feedback
is not localized to the anterior pituitary alone: the cited review also describes hypothalamic kisspeptin–GnRH pathways.
In the luteal phase the corpus luteum secretes progesterone; if pregnancy does not occur it degrades, progesterone falls,
and a new follicular phase begins. The schematic timing is not a fixed duration for every cycle.

## Depends on

- [Menstrual cycle model with ovarian-hormone delays](mathematical-homeostasis/menstrual-cycle-models/menstrual-cycle-model-with-ovarian-hormone-delays.md):
  pituitary–ovarian feedback with delayed estradiol in LH synthesis.
- [Menstrual cycle model with inhibin delay](mathematical-homeostasis/menstrual-cycle-models/menstrual-cycle-model-with-inhibin-delay.md):
  pituitary–ovarian feedback with current estradiol in LH synthesis.
- [Hill response function](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md):
  the estradiol response in both LH synthesis terms, with Hill coefficient $8$ and half-saturation constant $Km_{LH}$.

## Proof depends on

## Expansion

- A published model of the hypothalamic–pituitary–ovarian loop with explicit GnRH dynamics, ovarian feedback on GnRH
  and GnRH control of LH and FSH release, including its variables, parameters, domains and sign-switching or threshold term.
- A precise result for that model, such as conditions for a periodic solution or an LH surge.

No page in the expansion gives clinical, contraceptive or fertility guidance.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 27.2, Anatomy and Physiology of the Ovarian Reproductive System, "Hormonal Control of the Ovarian Cycle" (GnRH, FSH and LH; estrogen negative feedback; the switch to positive feedback and the LH surge; ovulation, luteinization, the luteal phase and its end), <https://openstax.org/books/anatomy-and-physiology-2e/pages/27-2-anatomy-and-physiology-of-the-ovarian-reproductive-system>.
- K. Skorupskaite, J. T. George and R. A. Anderson, "The kisspeptin-GnRH pathway in human reproductive health and disease", *Human Reproduction Update* 20(4) (2014), 485–500, <https://doi.org/10.1093/humupd/dmu009>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4063702/>, Figure 1 with its legend (hypothalamic kisspeptin–GnRH signaling and negative and positive sex-steroid feedback in humans).
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 17.2, Hormones, "Regulation of Hormone Secretion" (definitions of negative and positive feedback), <https://openstax.org/books/anatomy-and-physiology-2e/pages/17-2-hormones>.
