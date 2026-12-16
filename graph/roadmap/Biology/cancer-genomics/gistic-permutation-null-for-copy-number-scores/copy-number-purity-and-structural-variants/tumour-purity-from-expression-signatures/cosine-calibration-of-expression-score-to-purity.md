# Cosine calibration of an expression score to tumour purity

Tumour purity is the fraction of cells in a specimen that are malignant. The ESTIMATE calibration predicts that fraction from an expression score for the same specimen; it does not count the cells.

**Definition.** For one bulk tumour expression profile, let $E$ be the combined score of the reported stromal and immune [single-sample enrichment scores](single-sample-gene-set-enrichment-score.md) in the published Affymetrix calibration. The two signatures have 141 genes each; the scoring background consists of the study's 10,412 common genes. Given $E$ on that scale, the fitted rule predicts

$$
\widehat p(E)=\cos(0.6049872018+0.0001467884\,E),
$$

where the argument is in radians. The target is a fraction in $[0,1]$; the predicted value is not an identity for that fraction.

## Calibration and validation data

The reference values were themselves purity estimates from DNA copy-number data (ABSOLUTE), not observed cell fractions. The authors fitted the curve on 995 TCGA Affymetrix profiles after excluding six of 1,001. They reported Pearson correlations between the two estimates of 0.74 in that dataset and 0.87 in an independent set of 195 samples. These are cohort observations, not bounds on the prediction error for an individual specimen.

## Depends on

- [Single-sample gene-set enrichment score](single-sample-gene-set-enrichment-score.md), for the stromal and immune score contributions. The calibration takes their reported sum as input.

## Proof depends on

None; the coefficients specify a fitted rule.

## Sources

- K. Yoshihara et al., [“Inferring tumour purity and stromal and immune cell admixture from expression data”](https://doi.org/10.1038/ncomms3612), *Nature Communications* 4 (2013), 2612. Methods, **“ESTIMATE,” equation (1)** (combined score and fitted rule); “Gene selection,” last paragraph, and Supplementary Data 1 (the signatures); “Mutation analysis,” opening paragraph (the scoring background). Results, **“Prediction of tumour purity using ESTIMATE,”** and Supplementary Figure S8b–c report the fitting and independent-validation comparisons.
