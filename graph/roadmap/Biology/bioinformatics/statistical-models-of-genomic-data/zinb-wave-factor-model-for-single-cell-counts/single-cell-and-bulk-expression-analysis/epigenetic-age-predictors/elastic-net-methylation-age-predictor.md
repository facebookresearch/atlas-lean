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

**The source's claims beyond the statement above.** Horvath regresses a transformed age: he regressed a transformed chronological age on the CpGs with penalized regression (an elastic net) (Results, "The multi-tissue age predictor used for defining DNAm age"). Of the calibration he writes that, on the calibration curve shown in red (its formula is in Additional file 2), the dependence is logarithmic up to adulthood and later slows into a linear one (Figure 6B); he reads the curve's rate of change as the clock's ticking rate, and finds in these terms that growth of the organism, with the cell division that goes with it, gives a fast ticking rate that, after adulthood, settles to a constant rate, the linear dependence (Results, "The changing ticking rate of the epigenetic clock"). The legend of Figure 6B plots, over the training data, the 353 clock CpGs' weighted mean against chronological age, and says that the red curve's rate of change can be read as the tick rate.

On accuracy, the age correlation cannot be used to study the calibration of DNAm, cannot be computed for data sets in which all subjects share a single chronological age, as cord blood samples of newborns do, and is strongly affected by how widely ages vary (as the source explains later), while the median error suits checking for poor calibration of DNAm age (Results, "Predictive accuracy across different tissues"). Applying the predictor to the individual training data sets gives biased results, whereas a leave-one-data-set-out cross-validation (LOOCV) analysis estimates each data set's predictive accuracy without bias; and the standard deviation correlates significantly (r = 0.49, *P* = 4E-5; Figure 3A) to the age correlation as estimated by LOOCV for that data set, while how large the data set is shows no significant link to the age correlation (Figure 3B) (Results, "The age correlation in a data set is determined by the standard deviation of age").

## Sources

- S. Horvath, "DNA methylation age of human tissues and cell types", Genome Biology 14 (2013), R115, Results sections "The multi-tissue age predictor used for defining DNAm age", "Predictive accuracy across different tissues", "The age correlation in a data set is determined by the standard deviation of age" and "The changing ticking rate of the epigenetic clock", and Materials and methods section "Definition of DNAm age using a penalized regression model" and Additional file 2 (age calibration with adult age $20$ and its inverse), <https://doi.org/10.1186/gb-2013-14-10-r115>, PMCID: PMC4015143.
- H. Zou and T. Hastie, "Regularization and variable selection via the elastic net", Journal of the Royal Statistical Society B 67 (2005), 301–320.
