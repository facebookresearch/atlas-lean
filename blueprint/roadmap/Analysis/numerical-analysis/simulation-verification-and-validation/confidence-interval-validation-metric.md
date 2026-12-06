# Confidence-interval validation metric

Let $y_m$ be the value of a system response quantity predicted by a deterministic computational model at one operating condition, and let $y_{e,1}, \dots, y_{e,n}$ be $n \ge 2$ measurements of that quantity in repeated validation experiments at the same condition, with sample mean $\bar y_e$ and [sample standard deviation](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/sample-std-dev.md) $s$. Let $\mu$ be the mean of the population of experimental outcomes, and $t$ a critical value (the upper $\alpha/2$ point of Student's t law with $n - 1$ degrees of freedom, for a confidence level $1 - \alpha$ with $0 < \alpha < 1$). The **confidence-interval validation metric** at that condition reports

- the **estimated model error** $\tilde E = y_m - \bar y_e$, and
- the interval $\big[\tilde E - t\,s/\sqrt n,\ \tilde E + t\,s/\sqrt n\big]$ for the **true model error** $E = y_m - \mu$.

The interval is the image of the [t-interval](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/t-interval.md) for $\mu$ under the reflection $x \mapsto y_m - x$, so $E$ lies in it exactly when $\mu$ lies in the t-interval. Its coverage is therefore the [exact coverage of the two-sided t-interval](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/t-interval-coverage.md): $1 - \alpha$ for independent, identically distributed normal measurements with nonzero variance. The source states the interval with strict inequalities; for such samples the endpoints have probability zero, so the coverage is the same. For independent, identically distributed measurements with finite, nonzero variance, the central limit theorem makes the coverage tend to $1 - \alpha$ as $n \to \infty$; the exact finite-sample guarantee above uses the normal model.

The source uses a 90 per cent level, $\alpha = 0.1$. The metric measures error relative to the mean of the experiments, which is the uncertain referent: an undetected bias in the experiment enters $E$ unnoticed. The model value $y_m$ is treated as exact, so its numerical error must already have been estimated and shown small against the interval, as solution verification does ([Verification, validation and uncertainty workflow](verification-validation-and-uncertainty-workflow.md)). The interval is symmetric about $\tilde E$ and shrinks like $s/\sqrt n$. The metric quantifies agreement at one condition; whether the model is adequate for an intended use is a separate judgment against an accuracy requirement.

## Expansion

Statement prerequisites:

- [Student t-interval for a mean](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/t-interval.md)
- [Sample standard deviation](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/sample-std-dev.md)

## Informally uses

- [Exact coverage of the two-sided t-interval](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/t-interval-coverage.md): the source derives the interval for the true error from the confidence interval for the mean, and the coverage remark above rests on it.

## Sources

- W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and Experiment: Validation Metrics*, Sandia Report SAND2005-4302, Sandia National Laboratories, August 2005, Section 4, "Validation Metric for One Condition": Subsection 4.1.1 (the confidence interval for a mean, following Devore, Chapter 7) and Subsection 4.1.2 (the estimated error, Eq. (7); the true error, Eq. (9); the interval for the true error, Eq. (14), and at 90 per cent, Eq. (15); the characteristics of the metric and the primacy of the experimental referent, including the risk of an undetected experimental bias), with the example of Section 4.2. Published as *Journal of Computational Physics* 217(1) (2006), 5–36, doi:10.1016/j.jcp.2006.03.037; the section and equation numbers given here are those of the report. <https://www.osti.gov/servlets/purl/876365>
