# Goodnight's conversion of epistatic to additive variance after a bottleneck

After a founder event with inbreeding $F$, additive-by-additive epistasis between unlinked loci contributes $4F(1-F)V_{AA}$ to the expected additive variance, which exceeds its ancestral value when $F>0$ and $4(1-F)V_{AA}>V_A$.

Let a random-mating population have additive variance $V_A$ and additive-by-additive variance $V_{AA}$ from pairs of unlinked biallelic loci, no dominance, and let derived populations be founded by drift with inbreeding coefficient $F\in[0,1]$.

**Theorem (Goodnight, 1988).** Under the hypotheses above the expected additive variance within derived populations is

$$
\mathbb{E}V_A'=(1-F)\,V_A+4F(1-F)\,V_{AA}.
$$

Thus $\mathbb{E}V_A'-V_A=F\bigl[4(1-F)V_{AA}-V_A\bigr]$, which is positive exactly when $F>0$ and $4(1-F)V_{AA}>V_A$.

## Depends on

None.

## Proof depends on

- [Cockerham–Kempthorne variance components](../../covariance-between-relatives/cockerham-components.md)
- [Genetic covariance of relatives in Cockerham form](../../covariance-between-relatives/cov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-locus additive-by-additive model and identity by descent after a bottleneck.
2. Expected average effects in derived populations.
3. Formula for E[V_A'] and the increase condition.

## Sources

- [C. J. Goodnight, *Epistasis and the effect of founder events on the additive genetic variance*, Evolution 42 (1988), 441-454](https://doi.org/10.1111/j.1558-5646.1988.tb04151.x)
