# Gland-fission cellular automaton with Gaussian fitness changes

Sottoriva and colleagues model colorectal tumour growth on a three-dimensional
lattice, with the gland rather than the individual cell as the unit of growth.
The model links growth by fission to inherited somatic alterations and changes
in gland fitness. Its components are described on separate pages:

- [Source parameters](../../phenotype-structured-models-of-tumour-evolution/part-02/source-params.md) and the [initial configuration](../../phenotype-structured-models-of-tumour-evolution/part-02/initial.md).
- [One update of the automaton](../../phenotype-structured-models-of-tumour-evolution/part-02/step.md) and the [configuration after a specified number of updates](../../phenotype-structured-models-of-tumour-evolution/part-02/config-2.md).
- [Daughter glands and inherited alterations](../../phenotype-structured-models-of-tumour-evolution/part-02/daughter.md), the [fitness law after a new alteration](../../phenotype-structured-models-of-tumour-evolution/part-02/draw-law-map-new-fitness.md), and [fitness when the Gaussian increment has zero scale](../../phenotype-structured-models-of-tumour-evolution/part-02/fitness-eq-one-of-fitness-sd-eq-zero.md).
- The [law of the random draws across updates](../../phenotype-structured-models-of-tumour-evolution/part-02/draw-seq-law.md).
- The [first configuration that reaches the target](../../phenotype-structured-models-of-tumour-evolution/part-02/final-tumour.md), the [left](../../phenotype-structured-models-of-tumour-evolution/part-02/left-sample.md) and [right](../../phenotype-structured-models-of-tumour-evolution/part-02/right-sample.md) samples, and each [sampled alteration’s presence pattern](../../phenotype-structured-models-of-tumour-evolution/part-02/sample-pattern.md).

The paper describes left- and right-side sampling; the linked model selects
these samples by lexicographic site order. The [inference procedure](approximate-bayesian-computation-from-multi-region-alteration-patterns.md)
is separate from the automaton.

## Sources

- A. Sottoriva, H. Kang, Z. Ma, T. A. Graham, M. P. Salomon, J. Zhao, P. Marjoram, K. Siegmund,
  M. F. Press, D. Shibata, C. Curtis, "A Big Bang model of human colorectal tumor growth", Nature
  Genetics 47 (2015) 209-216, Online Methods, "Computational framework",
  <https://doi.org/10.1038/ng.3214> (PMC4575589).
