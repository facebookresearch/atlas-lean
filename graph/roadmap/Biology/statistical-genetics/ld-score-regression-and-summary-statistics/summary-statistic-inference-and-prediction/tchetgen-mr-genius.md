# MR-GENIUS identification by heteroscedasticity

With a possibly invalid instrument, the causal effect is identified when the exposure's conditional variance covaries with the instrument and the exposure–error covariance does not depend on the instrument.

Let $Y=\beta A+\gamma(G)+U$ with an arbitrary pleiotropic function $\gamma$, exposure $A$ and instrument $G$ such that the moment below is integrable; assume (i) $\operatorname{Cov}(A,U\mid G)$ does not depend on $G$ and (ii) $\mathbb{E}[(G-\mathbb{E}G)\operatorname{Var}(A\mid G)]\ne0$.

**Theorem (Tchetgen Tchetgen, Sun and Walter, 2021).** Under the hypotheses above $\beta$ is the unique solution $b$ of

$$
\mathbb{E}\bigl[(G-\mathbb{E}G)\,(A-\mathbb{E}[A\mid G])\,(Y-bA)\bigr]=0,
$$

because the left side equals $(\beta-b)\,\mathbb{E}[(G-\mathbb{E}G)\operatorname{Var}(A\mid G)]$. Asymptotic normality of the resulting estimator requires further sampling and nuisance-estimation conditions from the source and is not claimed here.

## Depends on

None.

## Proof depends on

- [Wald ratio identity](../../mendelian-randomization/covariance-div-covariance.md)
- [Inverse-variance-weighted estimator](../../mendelian-randomization/ivw.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Invalid-instrument model with additive pleiotropy.
2. Heteroscedasticity moment and identification.
3. Estimator and its asymptotics.

## Sources

- [E. J. Tchetgen Tchetgen, B. Sun and S. Walter, *The GENIUS approach to robust Mendelian randomization inference*, Statistical Science 36 (2021), 443-464](https://doi.org/10.1214/20-STS802)
