# The lattice estimate behind scalar Gaussian convolution

Expand the proof input cited for the scalar convolution lemma: the discrete Gaussian linear-combination theorem of Micciancio and Peikert. Isolate the lattice estimate for independent integer Gaussian inputs of possibly different widths, a primitive integer coefficient vector, and an explicit smoothing error. Keep the statistical error as a parameter: the sparse-secret application uses one bound for each of several independent rows.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Sources

- D. Micciancio and C. Peikert, [“Hardness of SIS and LWE with Small Parameters,”](https://doi.org/10.1007/978-3-642-40041-4_2) CRYPTO 2013, Theorem 3, as cited in both restatements below.
- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.2, Lemma 2.5.
- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.1, Lemma 6 and §4, proof of Lemma 13.
