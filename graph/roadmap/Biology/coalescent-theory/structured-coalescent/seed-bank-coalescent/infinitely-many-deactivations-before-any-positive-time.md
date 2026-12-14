# Infinitely many deactivations occur before any positive time

Consider the [coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
with $c,K\in(0,\infty)$, started from infinitely many active and no dormant blocks. Let $A_t^\infty$
be the cumulative number of white-block deactivations before time $t$. Then

$$
\mathbb P\!\left(\forall t>0,\ A_t^\infty=\infty\right)=1.
$$

For the corresponding finite sample started from $(n,0)$, write $A_t^n$ for its cumulative white-block
deactivations. At white active count $j$, the next decrease is a deactivation with probability

$$
p_j=\frac{cj}{\binom j2+cj}=\frac{2c}{j+2c-1}.
$$

For every $t>0$ and $\kappa\in\mathbb N$,

$$
\lim_{n\to\infty}\mathbb P(A_t^n<\kappa)=0.
$$

## Depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)

## Proof depends on

- [Coupling inequalities and monotonicity of the coloured seed-bank coalescent](coloured-seed-bank-coalescent-dominance.md)
- [Kingman's coalescent comes down from infinity](../../partition-valued-kingman-coalescent/kingman-s-coalescent-comes-down-from-infinity.md)
- Competing exponential clocks and independence of jump types and holding times.
- Expectation and variance of sums of independent [Bernoulli random variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md).
- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- Finite-sample coupling and monotonicity in time.

## Expansion

1. Prove by Kingman comparison that the white active count satisfies $\mathbb P(\underline N_t^{(\infty,0)}<\infty)=1$ for each $t>0$.
2. Prove that the holding times $\tau_{j-1}^n-\tau_j^n$ are exponential of rate $\lambda_j=\binom j2+cj$ and that the deactivation indicators $X_j^n$ are independent Bernoulli$(p_j)$ variables independent of the holding times.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, proof of Theorem 4.1, equations (4.2)–(4.12).
