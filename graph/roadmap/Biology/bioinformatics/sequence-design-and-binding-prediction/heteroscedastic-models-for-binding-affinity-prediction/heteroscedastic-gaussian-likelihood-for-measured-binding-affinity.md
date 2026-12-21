# Joint loss for affinity and observed presentation labels

For a parameter $\theta$, a finite sample of inputs $x_i$ (peptide and MHC allele pairs), each with an optional affinity label $a_i$ (a measurement, an upper bound or a lower bound) and an optional binary presentation label $y_i$, and a model giving each input a predicted mean $\mu_\theta(x)$, a variance $\sigma^2_\theta(x) \ge 0$ and a presentation law $p_\theta(x)$ on $\{\mathrm{true}, \mathrm{false}\}$, the joint affinity and presentation loss is the extended real

$$\mathcal L(\theta) = \mathcal L_{\mathrm{aff}}(\theta) + \sum_{i:\ y_i\ \text{observed}} \mathrm{CE}\big(y_i, p_\theta(x_i)\big).$$

Here $\mathcal L_{\mathrm{aff}}$ is the real heteroscedastic affinity loss (`Domains.Biology.Immunology.HeteroscedasticAffinity.affinityLoss`), summed over the examples whose affinity label is observed. Each [presentation term](presentation-term.md) is the binary cross-entropy $\mathrm{CE}(y, p) = -\log p(y)$ in natural-log units, and it is $+\infty$ at an observed label of probability $0$.
For an exact measurement at positive variance, the affinity term is the negative log-density; at zero variance it contributes zero by convention.

## Remarks

The source's claims beyond the statement above. Zeng and Gifford (2019, §2.2, “Model structure”) describe the affinity component as the logarithm of the probability given to the measured affinity by the Gaussian over affinities that the model outputs.

## Sources

- H. Zeng, D. K. Gifford, "DeepLigand: accurate prediction of MHC class I ligands using peptide embedding", Bioinformatics 35 (2019), i278–i283, <https://doi.org/10.1093/bioinformatics/btz330> (PMC6612839), Section 2.2, "Model structure".
