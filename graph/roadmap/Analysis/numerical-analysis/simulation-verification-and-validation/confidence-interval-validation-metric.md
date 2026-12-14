# Confidence-interval validation metric

Let $y_m$ be the value of a system response quantity predicted by a deterministic computational model at one operating condition, and let $y_{e,1}, \dots, y_{e,n}$ be $n$ measurements of that quantity in repeated validation experiments at the same condition, with sample mean $\bar y_e$ and [sample standard deviation](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/sample-std-dev.md) $s$ (the square root of the Bessel-corrected sample variance). For a critical value $t$, the **confidence-interval validation metric** at that condition reports

- the **estimated model error** $\tilde E = y_m - \bar y_e$, and
- the closed interval $\big[\tilde E - t\,s/\sqrt n,\ \tilde E + t\,s/\sqrt n\big]$, symmetric about $\tilde E$ with half-width $t\,s/\sqrt n$, for the **true model error** $E = y_m - \mu$, where $\mu$ is the mean of the population of experimental outcomes.

For inference, $n \ge 2$ and $t$ is the upper $\alpha/2$ point of Student's t law with $n - 1$ degrees of freedom, for a confidence level $1 - \alpha$ with $0 < \alpha < 1$. The source uses a 90 per cent level, $\alpha = 0.1$.

## Related topics

- [Validation Interval eq image](validation-interval-eq-image.md) and [Sub mem validation Interval iff](sub-mem-validation-interval-iff.md): the interval is the image of the [t-interval](../../../Chemistry/analytical-chemistry/statistical-treatment-of-analytical-data/t-interval.md) for $\mu$ under the reflection $x \mapsto y_m - x$, so $E$ lies in it exactly when $\mu$ lies in the t-interval.
- [Validation Interval coverage normal](validation-interval-coverage-normal.md): for independent, identically distributed normal measurements with nonzero variance and $n \ge 2$, the interval covers $E$ with probability exactly $1 - \alpha$.
- [Simulation verification and validation](validation-interval-coverage-tendsto.md): for independent, identically distributed measurements with finite, nonzero variance, the coverage tends to $1 - \alpha$ as $n \to \infty$.

## Sources

- W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and Experiment: Validation Metrics*, Sandia Report SAND2005-4302, Sandia National Laboratories, August 2005, Section 4, "Validation Metric for One Condition": Subsection 4.1.1 (the confidence interval for a mean, following Devore, Chapter 7) and Subsection 4.1.2 (the estimated error, Eq. (7); the true error, Eq. (9); the interval for the true error, Eq. (14), and at 90 per cent, Eq. (15); the characteristics of the metric and the primacy of the experimental referent, including the risk of an undetected experimental bias), with the example of Section 4.2. Published as *Journal of Computational Physics* 217(1) (2006), 5–36, doi:10.1016/j.jcp.2006.03.037; the section and equation numbers given here are those of the report. <https://www.osti.gov/servlets/purl/876365>
