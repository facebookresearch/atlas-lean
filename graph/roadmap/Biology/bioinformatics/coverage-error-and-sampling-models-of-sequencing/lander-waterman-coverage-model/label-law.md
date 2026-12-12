# Source labels of the reads

For `N` reads and a target abundance `p ∈ [0, 1]`,
`labelLaw N p` is the law of the labels `b : Fin N → Bool`, read `i` coming from the target
species when `b i = true`: the labels are independent and `b i = true` with probability `p`
(the Bernoulli law `bernoulliMeasure true false p`).

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013) 1141–1161, Section 4.1 (each read independently represents the target species with Bernoulli probability `α`).
