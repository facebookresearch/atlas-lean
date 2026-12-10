# The observed law factorizes over the c-components

For a Bayesian network whose nodes take
values in a finite nonempty set, with latent node set $L$, and for every observed assignment $v$ (no
positivity hypothesis), $P(v) = \prod_{S} Q[S](v)$, the product over the c-components $S$ of the
latent projection, where $P$ is the observed law (`observedLaw`) and $Q[S](v)$ the Q-factor
(`qFactor`) of $S$ at $v$.

## Sources

- J. Tian and J. Pearl, "A general identification condition for causal effects", AAAI 2002, eqs. (27)–(28).
