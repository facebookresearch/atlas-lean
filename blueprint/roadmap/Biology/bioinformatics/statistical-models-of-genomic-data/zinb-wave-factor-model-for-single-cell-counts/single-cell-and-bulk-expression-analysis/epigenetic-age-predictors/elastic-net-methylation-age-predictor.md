# Elastic-net multi-tissue DNA methylation age predictor

Let samples $i = 1, \dots, N$ have chronological ages $t_i \ge 0$ and methylation levels $x_{ij} \in [0, 1]$ (fraction of methylated molecules, the beta value) at CpG sites $j = 1, \dots, P$ measured on a common array platform; in the original construction $P = 21{,}369$ sites, those present on both array generations and with fewer than ten missing values.

**Calibration.** With adult age $20$, let

$$F(t) = \begin{cases} \ln(t+1) - \ln 21, & 0 \le t \le 20,\\ (t - 20)/21, & t > 20, \end{cases}$$

a continuous strictly increasing map of $[0, \infty)$ onto $[-\ln 21, \infty)$, logarithmic up to adulthood and affine afterwards, and regress $y_i = F(t_i)$ rather than $t_i$ itself. The inverse calibration used for prediction is the map $F^{-1} : \mathbb{R} \to (-1, \infty)$,

$$F^{-1}(y) = \begin{cases} 21\,e^{y} - 1, & y \le 0,\\ 21\,y + 20, & y > 0, \end{cases}$$

which extends the inverse of $F$ to every real value, so that a fitted value below $-\ln 21$ gives a negative (prenatal) age.

**Definition (predictor).** For a mixing parameter $\alpha \in [0, 1]$ and penalty $\lambda > 0$, the elastic-net estimate is

$$(\hat b_0, \hat b) \;=\; \arg\min_{b_0 \in \mathbb{R},\, b \in \mathbb{R}^{P}} \; \frac{1}{2N} \sum_{i=1}^{N} \Bigl( y_i - b_0 - \sum_{j=1}^{P} b_j x_{ij} \Bigr)^{2} \;+\; \lambda \Bigl[ \tfrac{1 - \alpha}{2} \lVert b \rVert_2^{2} + \alpha \lVert b \rVert_1 \Bigr],$$

and the methylation age of a sample with profile $x$ is

$$\mathrm{DNAmAge}(x) \;=\; F^{-1}\Bigl( \hat b_0 + \sum_{j=1}^{P} \hat b_j x_j \Bigr).$$

With $\alpha = 0.5$ and $\lambda = 0.0226$ chosen by cross-validation on the training data, the fitted model of the source has $353$ sites with $\hat b_j \neq 0$, the clock CpGs. **Age acceleration** of a sample is the residual $\mathrm{DNAmAge}(x) - t$.

## Remarks

**The source's claims beyond the statement above.** Horvath regresses a transformed age: "a transformed version of chronological age was regressed on the CpGs using a penalized regression model (elastic net)" (Results, "The multi-tissue age predictor used for defining DNAm age"). Of the calibration he writes: "The red calibration curve (formula in Additional file 2) reveals a logarithmic dependence until adulthood that slows to a linear dependence later in life (Figure 6B). I interpret the rate of change (of this red curve) as the ticking rate of the epigenetic clock. Using this terminology, I find that organismal growth (and concomitant cell division) leads to a high ticking rate that slows down to a constant ticking rate (linear dependence) after adulthood." (Results, "The changing ticking rate of the epigenetic clock"). The legend of Figure 6B reads: "The weighted average of the 353 clock CpGs versus chronological age in the training data sets. The rate of change of the red curve can be interpreted as tick rate."

On accuracy, the age correlation "cannot be used for studying whether DNAm is well calibrated, it cannot be calculated in data sets whose subjects have the same chronological age (for example, cord blood samples from newborns), and it strongly depends on the standard deviation of age (as described below)", while the median error "is well suited for studying whether DNAm age is poorly calibrated" (Results, "Predictive accuracy across different tissues"). Applying the predictor to individual data sets "leads to biased results in the training data sets", whereas "leave-one-data-set-out cross-validation (LOOCV) analysis, leads to unbiased estimates of the predictive accuracy for each data set"; and "the standard deviation is significantly correlated (r = 0.49, *P* = 4E-5; Figure 3A) with the corresponding LOOCV estimate of the age correlation. In contrast, the sample size of the data set has no significant relationship with the age correlation (Figure 3B)." (Results, "The age correlation in a data set is determined by the standard deviation of age").

## Sources

- S. Horvath, "DNA methylation age of human tissues and cell types", Genome Biology 14 (2013), R115, Results sections "The multi-tissue age predictor used for defining DNAm age", "Predictive accuracy across different tissues", "The age correlation in a data set is determined by the standard deviation of age" and "The changing ticking rate of the epigenetic clock", and Materials and methods section "Definition of DNAm age using a penalized regression model" and Additional file 2 (age calibration with adult age $20$ and its inverse), <https://doi.org/10.1186/gb-2013-14-10-r115>, PMCID: PMC4015143.
- H. Zou and T. Hastie, "Regularization and variable selection via the elastic net", Journal of the Royal Statistical Society B 67 (2005), 301–320.
