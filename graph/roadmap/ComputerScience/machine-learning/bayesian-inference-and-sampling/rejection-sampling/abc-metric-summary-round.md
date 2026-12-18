# One round of rejection ABC with a metric on summaries

In rejection approximate Bayesian computation (ABC), fix observed data $y$
and a summary statistic $S$ mapping data into a metric space $(E,d)$.
Let $\varepsilon \ge 0$ be the tolerance.

Draw a parameter $\theta$ from its prior distribution $\mu$, then simulate
one data set $X$ from the distribution $P_\theta$ for that parameter.
The round keeps $\theta$ exactly when

$$
d(S(X), S(y)) \le \varepsilon.
$$

Otherwise it discards $\theta$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Sources

- M. Sunnåker, A. G. Busetto, E. Numminen, J. Corander, M. Foll and C. Dessimoz, [*Approximate Bayesian Computation*](https://doi.org/10.1371/journal.pcbi.1002803), PLOS Computational Biology 9(1) (2013), e1002803, Method, [the rejection algorithm](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1002803#s3b) and [the displayed acceptance criterion for summaries](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1002803#pcbi.1002803.e037).
