# Identification of nonadditive random functions

In a model $Y = m(X, \varepsilon)$ where $m$ is continuous and, for each value of $X$, strictly increasing in a scalar unobservable $\varepsilon$ and onto the real line, and $\varepsilon$ is independent of $X$ with a continuous, strictly increasing distribution function, two structural functions are observationally equivalent exactly when they differ by a strictly increasing transformation of the unobservable; after a normalization such as $m(x_0, \bar x_1, \varepsilon) = \varepsilon$, the function is the composition of a conditional quantile function of $Y$ with a conditional distribution function of $Y$.

## Idea

Additive errors force every individual to respond to $X$ in the same way. Letting the unobservable enter nonadditively but monotonically keeps identification: the outcome of an individual with rank $q$ in the unobservable is the $q$-th conditional quantile of $Y$. The only lost information is the scale of the unobservable, which a normalization at one value of the covariates restores.

## Statements

- [Nonadditive models are identified up to a monotone transformation of the unobservable](observational-equivalence-of-nonadditive-models.md)
- [Nonadditive model with a monotone unobservable](nonadditive-model.md): the model and the notions of identification
- [Quantile representation of a normalized nonadditive function](quantile-representation-of-nonadditive-functions.md): the constructive form

## Sources

- R. L. Matzkin, "Nonparametric estimation of nonadditive random functions", *Econometrica* 71(5):1339–1375, 2003, <https://doi.org/10.1111/1468-0262.00452>, Sections 2–3.
