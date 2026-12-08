# Joint analysis for two-stage case–control association designs

A fraction `π ∈ (0, 1)`
of cases and controls is genotyped at all `M` markers; `passingMarkers` selects exactly the markers
with `|Z₁| > c₁` for genotyping on the remaining fraction. With equal per-individual information,
`jointStatistic π Z₁ Z₂ = √π Z₁ + √(1 - π) Z₂`.

The hypotheses `hstage₁` and `hstage₂` supply the standard-normal null limits of the standardized
allele-frequency statistics in the large-sample regime; `hindependent` expresses independent
stage samples. `Z₂` is the latent statistic on the remaining sample, observed only after
stage-one selection. These explicit null regularity hypotheses avoid claiming normality for
arbitrary finite samples or dependent observations. Then `(Z₁, Zjoint)` converges to the bivariate
standard normal law with correlation `√π`, and the marker-wise rejection probability converges to
`P(|Z₁| > c₁, |Zjoint| > c₂)` under that law. Not stated here: for a target `α` (for example
`0.05 / M`) the joint threshold solves this equation, as in `calibratedThresholds π c₁ α`.

The expected cost is `M n₁ κ₁ + E[number passing stage one] n₂ κ₂`. Measurability is explicit,
and `X₁` contains the first-stage statistics of all markers, including associated markers;
there is no independence assumption between markers. Not stated here: the design problems
of minimum cost at a required power and maximum power within a budget, over equal or separate
stage-one fractions of cases and controls, which `minimumCostDesigns` and `maximumPowerDesigns`
define.

## Sources

- S. A. Stanhope and A. D. Skol, "Improved minimum cost and maximum power two stage genome-wide association study designs", PLoS ONE 7 (2012), e42367, https://doi.org/10.1371/journal.pone.0042367, Methods (statistics, critical values, cost and power optimization); A. D. Skol, L. J. Scott, G. R. Abecasis and M. Boehnke, "Joint analysis is more efficient than replication-based analysis for two-stage genome-wide association studies", Nature Genetics 38 (2006), 209–213, https://doi.org/10.1038/ng1706.
