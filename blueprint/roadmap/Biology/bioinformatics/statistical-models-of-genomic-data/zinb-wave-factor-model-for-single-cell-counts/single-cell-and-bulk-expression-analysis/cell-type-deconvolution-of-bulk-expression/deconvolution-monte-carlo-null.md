# Monte Carlo null procedure for deconvolution goodness of fit

For `G > 0` marker genes,
`I > 0` null draws and ν-SVR cost `C > 0`, restrict the finite whole-transcriptome profile `M`
along the distinct marker indices `markers`. Fit every profile separately with `deconvolve` and
reconstruct with `B *ᵥ p`. The score is the signed Pearson correlation of a profile with its
reconstruction; it exists exactly when fractions are returned and both vectors are nonconstant.
Otherwise there is no score.

A supplied joint probability mass function `sampling` on the `I` arrays of `G` parent-gene
indices describes the random draws. Each selected index has uniform marginal mass `1 / T`, so
expression values are sampled from the whole parent profile, retaining gene multiplicities.
The page leaves replacement unspecified: no independence or distinctness of the selected indices
is imposed, within or between draws. This is a specification for such supplied sampling laws,
not a choice of a replacement convention.

For the realized batch `draw` in the support of `sampling`, assume every refitted null score
exists (`hNull`). Write `d i` for these scores. If the observed score `R` exists, the reported
value is `#{i | R ≤ d i} / I`. Ties and repeated draws count,
with no pseudocount; a missing observed or null score instead gives `none`. The original work uses
`I = 500`. This specifies the procedure used to test the null that none of the signature's cell
types is present; it asserts no calibration or deterministic implication of absence.

## Sources

- A. M. Newman et al., "Robust enumeration of cell subsets from tissue expression profiles", Nature Methods 12 (2015), 453–457, Online Methods, "P-value estimation", https://doi.org/10.1038/nmeth.3337.
