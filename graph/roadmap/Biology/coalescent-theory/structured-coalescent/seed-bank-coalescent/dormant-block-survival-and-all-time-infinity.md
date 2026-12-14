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

- [Infinitely many deactivations occur before any positive time](infinitely-many-deactivations-before-any-positive-time.md)
- Independent exponential dormant holding times of rate $cK$.
- Binomial lower-tail convergence with fixed positive success probability.
- Positive-time finiteness of the white active count under Kingman comparison.
- Monotonicity of the white total and white active counts.

## Expansion

1. Establish that infinitely many distinct white blocks enter the seed bank before each fixed
   $t>0$. Select any finite $n$ of these deactivation events using the white active-count path and
   its jump types. Realize their dormant holding times as independent rate-$cK$ exponentials,
   independent of that descent; its transition rates do not depend on the dormant count.

2. Write $r_i<t$ for their entry times and $E_i$ for their holding times. Prove, conditionally on
   the entry times, that their survival indicators are independent and satisfy
   $$
   \mathbb P(E_i>t-r_i\mid r_1,\ldots,r_n)=e^{-cK(t-r_i)}\geq e^{-cKt}.
   $$
   Use the absence of dormant mergers and the removal of white labels at reactivation to obtain
   $$
   \underline M_t\geq\sum_{i=1}^n\mathbf1_{\{E_i>t-r_i\}}.
   $$

3. Set $p_t=e^{-cKt}>0$ and establish, for every nonnegative integer $\kappa$ and $n>\kappa$,
   $$
   \mathbb P(\underline M_t\leq\kappa)
   \leq
   \mathbb P\!\left(\operatorname{Binomial}(n,p_t)\leq\kappa\right)
   =
   \sum_{i=0}^{\kappa}\binom ni p_t^i(1-p_t)^{n-i}
   \longrightarrow0.
   $$
   Deduce fixed-time infinity of $\underline M_t$ and then of $M_t$ by the coupling inequality.

4. Intersect the fixed-time white-total infinity events over positive rational times.
   For any $t>0$, choose a rational $q>t$ and use the nonincreasing white total to prove
   $$
   \underline N_t+\underline M_t
   \geq\underline N_q+\underline M_q=\infty.
   $$

5. Intersect the positive rational-time finiteness events for $\underline N_t$.
   For any $t>0$, choose a rational $0<q<t$ and use the nonincreasing white active count to prove
   $\underline N_t\leq\underline N_q<\infty$. Combine this with simultaneous white-total infinity
   to obtain $\underline M_t=\infty$ for every $t>0$, and transfer the conclusion to $M_t$ using
   $M_t\geq\underline M_t$ simultaneously in time.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, final survival and monotonicity argument in the proof of Theorem 4.1; Definition 3.1 for the reactivation rate.
- The published proof text writes $e^{-ct}$ in the binomial survival step, whereas the reactivation
  rate in Definition 3.1 is $cK$, so the survival probability over a duration $t$ is $e^{-cKt}$.
