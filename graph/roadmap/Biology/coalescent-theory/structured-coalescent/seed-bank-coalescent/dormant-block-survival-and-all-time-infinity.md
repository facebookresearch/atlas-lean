# Independent dormant-block survival and all-time infinity of the seed bank

Consider the [coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
with $c,K\in(0,\infty)$, started from $(\infty,0)$. Each white block entering the seed bank remains
dormant for an independent exponential holding time of rate $cK$. For each fixed $t>0$, the white
dormant count $\underline M_t$ stochastically dominates a binomial survival count with parameters
$n$ and $e^{-cKt}$ for every finite $n$. Consequently,

$$
\mathbb P(\underline M_t=\infty)=\mathbb P(M_t=\infty)=1
\qquad(t>0),
$$

and these assertions hold simultaneously:

$$
\mathbb P\!\left(\forall t>0,\ \underline M_t=M_t=\infty\right)=1.
$$

## Depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)

## Proof depends on

- [Coupling inequalities and monotonicity of the coloured seed-bank coalescent](coloured-seed-bank-coalescent-dominance.md)
- [Infinitely many deactivations occur before any positive time](infinitely-many-deactivations-before-any-positive-time.md)
- Independent exponential dormant holding times of rate $cK$.
- Binomial lower-tail convergence with fixed positive success probability.
- Positive-time finiteness of the white active count under Kingman comparison.
- Monotonicity of the white total and white active counts.

## Expansion

1. Realize the rate-$cK$ exponential dormant holding times of white blocks entering before $t$ as independent of each other and of the active-count descent, and prove conditional independence of their survival indicators given their entry times.
2. Complete the binomial lower-bound step at the reactivation rate $cK$ (survival probability $e^{-cKt}$, replacing the source's $e^{-ct}$ misprint).

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, final survival and monotonicity argument in the proof of Theorem 4.1; Definition 3.1 for the reactivation rate.
- The published proof text writes $e^{-ct}$ in the binomial survival step, whereas the reactivation
  rate in Definition 3.1 is $cK$, so the survival probability over a duration $t$ is $e^{-cKt}$.
