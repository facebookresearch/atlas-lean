# Elastic-net multi-tissue DNA methylation age predictor

Let samples $i = 1, \dots, N$, $N \ge 1$, have chronological ages $t_i \ge 0$ and methylation levels $x_{ij} \in [0, 1]$ (fraction of methylated molecules, the beta value) at CpG sites $j = 1, \dots, P$ measured on a common array platform. Let $\lambda > 0$ and $\alpha \in [0, 1]$.

**Calibration.** With adult age $20$, let

$$F(t) = \begin{cases} \ln(t+1) - \ln 21, & t \le 20,\\ (t - 20)/21, & t > 20, \end{cases} \qquad F^{-1}(y) = \begin{cases} 21\,e^{y} - 1, & y \le 0,\\ 21\,y + 20, & y > 0, \end{cases}$$

and regress $y_i = F(t_i)$ rather than $t_i$ itself.

**Predictor.** The elastic-net objective is

$$\Phi(b_0, b) \;=\; \frac{1}{2N} \sum_{i=1}^{N} \Bigl( y_i - b_0 - \sum_{j=1}^{P} b_j x_{ij} \Bigr)^{2} \;+\; \lambda \Bigl[ \tfrac{1 - \alpha}{2} \lVert b \rVert_2^{2} + \alpha \lVert b \rVert_1 \Bigr],$$

a *clock fit* is a minimizer $(\hat b_0, \hat b)$ of $\Phi$ over $\mathbb{R} \times \mathbb{R}^P$, the methylation age of a profile $x \in [0, 1]^P$ is $\mathrm{DNAmAge}(x) = F^{-1}\bigl( \hat b_0 + \sum_{j} \hat b_j x_j \bigr)$, and the **age acceleration** of a sample with profile $x$ and age $t$ is $\mathrm{DNAmAge}(x) - t$.

**Statement.**

1. $F$ is continuous and strictly increasing on $[0, \infty)$ and maps it bijectively onto $[-\ln 21, \infty)$; $F^{-1}$ is strictly increasing and maps $\mathbb{R}$ bijectively onto $(-1, \infty)$; $F^{-1}(F(t)) = t$ for $t \ge 0$ and $F(F^{-1}(y)) = y$ for every real $y$; and $F^{-1}(y) < 0$ exactly when $y < -\ln 21$, so a fitted value below $-\ln 21$ gives a negative (prenatal) age.
2. A clock fit exists; if $\alpha < 1$, $\Phi$ is strictly convex and the clock fit is unique. If $P \ge 1$ and $\alpha > 0$, the penalty is not differentiable at $b = 0$.
3. For every clock fit, $\mathrm{DNAmAge}(x) > -1$ for every profile $x$, two profiles are ordered by $\mathrm{DNAmAge}$ as by their affine scores $\hat b_0 + \sum_j \hat b_j x_j$, and, if $\alpha < 1$, sites with identical columns in the data get equal coefficients.

## Remarks

The source's claims beyond the statement above.

Horvath regresses a transformed age: "a transformed version of chronological age was regressed on the CpGs using a penalized regression model (elastic net)" (Results, "The multi-tissue age predictor used for defining DNAm age"). Of the calibration he writes: "The red calibration curve (formula in Additional file 2) reveals a logarithmic dependence until adulthood that slows to a linear dependence later in life (Figure 6B). I interpret the rate of change (of this red curve) as the ticking rate of the epigenetic clock. Using this terminology, I find that organismal growth (and concomitant cell division) leads to a high ticking rate that slows down to a constant ticking rate (linear dependence) after adulthood." (Results, "The changing ticking rate of the epigenetic clock"). The legend of Figure 6B reads: "The weighted average of the 353 clock CpGs versus chronological age in the training data sets. The rate of change of the red curve can be interpreted as tick rate."

On accuracy, the age correlation "cannot be used for studying whether DNAm is well calibrated, it cannot be calculated in data sets whose subjects have the same chronological age (for example, cord blood samples from newborns), and it strongly depends on the standard deviation of age (as described below)", while the median error "is well suited for studying whether DNAm age is poorly calibrated" (Results, "Predictive accuracy across different tissues"). Applying the predictor to individual data sets "leads to biased results in the training data sets", whereas "leave-one-data-set-out cross-validation (LOOCV) analysis, leads to unbiased estimates of the predictive accuracy for each data set"; and "the standard deviation is significantly correlated (r = 0.49, *P* = 4E-5; Figure 3A) with the corresponding LOOCV estimate of the age correlation. In contrast, the sample size of the data set has no significant relationship with the age correlation (Figure 3B)." (Results, "The age correlation in a data set is determined by the standard deviation of age").

## Sources

- S. Horvath, "DNA methylation age of human tissues and cell types", Genome Biology 14 (2013), R115, Results sections "The multi-tissue age predictor used for defining DNAm age", "Predictive accuracy across different tissues", "The age correlation in a data set is determined by the standard deviation of age" and "The changing ticking rate of the epigenetic clock", and Materials and methods section "Definition of DNAm age using a penalized regression model" and Additional file 2 (age calibration with adult age $20$ and its inverse), <https://doi.org/10.1186/gb-2013-14-10-r115>, PMCID: PMC4015143. Horvath fits the clock with glmnet's default standardization of the predictors (Additional file 2), so his back-transformed coefficients need not minimize the raw-scale objective $\Phi$ above at the same $\lambda$; the statements above are for $\Phi$ as displayed.
- H. Zou and T. Hastie, "Regularization and variable selection via the elastic net", Journal of the Royal Statistical Society B 67 (2005), 301–320.
