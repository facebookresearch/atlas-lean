# Efficient tests under a weak convergence assumption

If a statistic $X_T$ computed from the data converges weakly to a law $P(\theta)$ under every model the researcher is willing to entertain, and a test is required to have asymptotic null rejection probability at most $\alpha$ under all such models, then the best weighted-average-power test of the limiting problem, applied to $X_T$, is asymptotically efficient: no test that is valid in this sense has higher asymptotic weighted average power under any of these models.

## Idea

Plugging $X_T$ into an almost everywhere continuous limiting test transfers its level and power by the continuous mapping theorem. For the converse, any distribution of the data under an alternative can be tilted, through the likelihood ratio of the limiting laws evaluated at $X_T$, into a distribution under which $X_T$ converges to a null limit. A test valid for all models must control size under the tilted distribution, and then it can do no better than the Neyman–Pearson test between the tilted and the original distribution, which is the limiting test applied to $X_T$. The functional central limit theorem for a unit root test, for example, makes the point-optimal test of Elliott, Rothenberg and Stock efficient without assuming Gaussian disturbances.

## Statements

- [Efficient limiting tests are asymptotically efficient among tests valid under the weak convergence assumption](efficiency-of-plug-in-limiting-tests.md)
- [Tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md): the framework
- [A plug-in test based on an almost everywhere continuous limiting test keeps its limiting properties](plug-in-limiting-tests-keep-their-limiting-properties.md)

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>, Sections 2.1–2.4 and the Appendix.
