# Law of the pairwise samples

For a measurement graph `G` on a finite vertex type, a rate
`λ ≥ 0`, an error rate `θ ∈ [0, 1]` and labels `X`, the product over the edges `e` of `G`
(`Measure.pi`) of the laws `poissonSamples λ (noisyBit θ (edgeParity X e))`, carried to
`SampleList Bool` by `SampleList.mk`: on every edge,
independently, a Poisson(`λ`) number of independent samples, each equal to the parity of the
edge with probability `1 - θ` and to its negation with probability `θ`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.1, equations (1)–(2).
