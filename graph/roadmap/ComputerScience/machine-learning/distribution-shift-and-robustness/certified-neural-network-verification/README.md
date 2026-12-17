# Certified neural-network verification

Formal verification and certified robustness of neural networks: spectral and LipSDP Lipschitz certification, interval bound propagation (IBP), ReLU convex hulls, CROWN linear bounds, NP-hardness and convex-relaxation barriers, and Neyman–Pearson halfspace tightness, probit-Lipschitzness, and Monte Carlo smoothing certification.

- [Slope-restricted activation functions and quadratic sector condition](slope-restricted-activation-sector-condition.md)
- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](spectral-product-lipschitz-upper-bound.md)
- [Diagonal incremental quadratic constraint for coordinatewise slope-restricted activations](incremental-quadratic-constraint-for-activations.md)
- [LipSDP semidefinite certification of neural-network Lipschitz constants](lipsdp-semidefinite-lipschitz-certification.md)
- [Certified robustness radius from local Lipschitz constants and class margins](lipschitz-margin-certified-robustness-radius.md)
- [NP-hardness of computing exact Lipschitz constants of ReLU networks](exact-lipschitz-estimation-np-hardness.md)
- [Interval bound propagation for feedforward neural networks](interval-bound-propagation-for-affine-and-monotone-layers.md)
- [Soundness of interval bound propagation](ibp-soundness-and-wrapping-overapproximation.md)
- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)
- [CROWN linear relaxation and backward bound propagation](crown-linear-bounding-propagation.md)
- [Soundness and closed-form dual-norm bounds of CROWN](crown-soundness-and-dominance-over-ibp.md)
- [Dual network LP relaxation and the single-neuron convex relaxation barrier](dual-lp-and-convex-relaxation-barrier.md)
- [NP-completeness of exact verification for ReLU neural networks](relu-network-verification-np-completeness.md)
- [Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius](shifted-gaussian-neyman-pearson-halfspace-extremizer.md)
- [Probit-Lipschitz property of Gaussian-smoothed functions](gaussian-smoothed-classifier-probit-lipschitzness.md)
- [Finite-sample Monte Carlo certification guarantee for randomized smoothing](monte-carlo-randomized-smoothing-certify-soundness.md)
- [Curse of dimensionality for lp randomized smoothing when p > 2](curse-of-dimensionality-for-lp-randomized-smoothing.md)
- [Triangle relaxation of a ReLU verification objective](relu-triangle-verification-program.md)
- [Wong–Kolter backward dual recursion](wong-kolter-backward-dual-recursion.md)
- [The Wong–Kolter backward value bounds the triangle optimum](wong-kolter-backward-lower-bound.md)
- [The triangle relaxation is tightest among independent convex neuron relaxations](relu-triangle-optimal-at-fixed-bounds.md)

## Related topics

- [Randomized smoothing: the certified ℓ² radius](../randomized-smoothing-the-certified-radius/README.md): Gaussian shift bounds and the certified l2 radius theorem
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-lemma/README.md): likelihood-ratio optimality for simple binary hypotheses
- [Exact binomial tests and the Clopper–Pearson interval](../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/README.md): finite-sample one-sided binomial confidence bounds
- [Neural networks](../../neural-networks/README.md): piecewise-linear ReLU structure and expressivity
