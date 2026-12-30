# Gamma renewal model of chiasma interference

In the [renewal model without an obligate chiasma](../is-gamma-chiasma-model.md), gaps between successive chiasmata have a gamma distribution with shape $v \ge 1$ and scale $1/(2v)$ Morgans. The [shape parameter](../interference-parameter.md) controls how regularly chiasmata are spaced. The [Morgan calibration](../morgan-calibration.md) holds for every such shape. At shape one the model gives [Haldane's map function](../haldane-of-shape-one.md).

- [Chromatid](chromatid.md)
- [Sample](sample.md)
- [Model Measure](model-measure.md)
- [Epoch](epoch.md)
- [Window Indices](window-indices.md)
- [Obligate Indices](obligate-indices.md)
- [Obligate Mean](obligate-mean.md)
- [Calibration Discrepancy](calibration-discrepancy.md)
- [Two-sided stationary gamma chiasma construction, obligate variant and calibration](gamma-chiasma-calibration.md)

## Remarks

The source's claims beyond the statement above. Wong et al. also simulate an obligate-chiasma variant (Methods, "Simulating meiosis and recombination"): the first chiasma is placed uniformly at random on the chromosome, and the further chiasmata are laid out from it towards both ends at gamma-distributed distances. Because the first chiasma is forced, they do not take the gamma shape and scale from the formulas of the model above, but fit them by approximate Bayesian computation, aiming at two chiasmata on a bivalent of 100 cM.

## Sources

- W. Wong, E. A. Wenger, D. L. Hartl, D. F. Wirth, *Modeling the genetic relatedness of Plasmodium falciparum parasites following meiotic recombination and cotransmission*, PLoS Computational Biology 14 (2018), e1005923, <https://doi.org/10.1371/journal.pcbi.1005923>, PMCID PMC5777656. Methods, "Simulating meiosis and recombination" (gamma distribution with shape $v$ and scale $1/(2v)$, mean inter-chiasma distance 50 cM, independent sister-chromatid choice per chiasma, obligate-chiasma construction, ABC-MCMC distance $D'$ and pseudo-likelihood) and "Model selection: Non-obligate vs obligate chiasma model" (the chromosome-wise discrepancy and product pseudo-likelihood). The thinning, Morgan calibration and Haldane limit are derived here.
