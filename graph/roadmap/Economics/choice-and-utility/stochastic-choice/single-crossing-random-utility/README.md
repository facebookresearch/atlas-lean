# Single-crossing random utility models

A random utility model draws a strict ranking of a finite ordered set of alternatives at random and chooses the best available alternative under it. It is single-crossing when the rankings in its support can be listed so that every pair of alternatives is ranked against the order first and with it afterwards, switching at most once. The stochastic choice functions such models produce are exactly those satisfying monotonicity (adding alternatives to a menu never raises the probability of choosing an alternative already in it) and centrality (for alternatives $x \succ y \succ z$, if $y$ is chosen from $\{x, y, z\}$ with positive probability, then removing $z$ leaves the probability of choosing $x$ unchanged and removing $x$ leaves that of $z$ unchanged), and the model is recovered uniquely from them.

## Idea

Heterogeneity in risk aversion, patience or productivity typically orders preferences so that comparisons flip once, as in classical single-crossing conditions. Imposing this on a random utility model gives two easily tested conditions on choice frequencies. Centrality says that once the middle option of a triple is chosen at all, the two extremes stop affecting each other's choice probabilities. Unlike a general random utility model, the distribution over rankings is then pinned down.

## Statements

- [Characterization of single-crossing random utility by monotonicity and centrality](scrum-characterization-by-monotonicity-and-centrality.md)
- [Single-crossing random utility model](single-crossing-random-utility-model.md)
- [A single-crossing random utility model is identified by its choices](scrum-is-uniquely-identified.md)

## Sources

- J. Apesteguia, M. A. Ballester and J. Lu, "Single-crossing random utility models", *Econometrica* 85(2) (2017), 661–674, <https://doi.org/10.3982/ECTA14230>.
