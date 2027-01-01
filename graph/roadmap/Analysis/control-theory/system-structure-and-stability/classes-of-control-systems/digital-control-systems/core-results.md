# Digital control systems: core results

Controllers run in finite arithmetic: what rounding of signals and coefficients does to a loop, how continuous designs are made digital, and how quantization noise accumulates.

Mathematics Subject Classification (MSC2020): 93C62.

## Depends on

- [Zero-order-hold sampling of a linear time-invariant system](../../../transfer-functions-and-feedback/sampled-data-systems/zero-order-hold-sampled-system.md)

## Proof depends on

None.

## Expansion

A good expansion replaces this node by pages that each state one result and cite the source they follow. It has at least these, in this order:

1. Bilinear transformation of a continuous controller and frequency prewarping
2. Ultimate bound on the state of a stable loop with a uniform quantizer
3. Zero-input limit cycles of a second-order digital filter with rounding
4. Exclusion of nonzero overflow cycles for componentwise saturation after a linear update contracting a diagonal quadratic norm
5. Sensitivity of closed-loop poles to rounding of controller coefficients in different realizations
6. Invariance of the input–output transfer function but not the accumulated internal round-off noise variance under nonsingular state coordinate transformations
7. White-noise model of uniform quantization and conditions for its exactness
8. Mullis–Roberts lower bound on round-off noise gain

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Fixed-point FIR filters](../../../../../InformationTheory/signal-processing/fixed-point-fir-filters/README.md)
- [Sampled-data systems](../../../transfer-functions-and-feedback/sampled-data-systems/README.md)
- [Saturating round-half-up quantization](../../../../numerical-analysis/interval-arithmetic-and-certified-computation/saturating-round-half-up-quantization/README.md)
- [Floating-point arithmetic and rounding](../../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 93C62, for the scope of the subject.
