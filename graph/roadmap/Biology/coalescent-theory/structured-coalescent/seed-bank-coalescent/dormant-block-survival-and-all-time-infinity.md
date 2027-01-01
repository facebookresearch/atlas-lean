# Independent dormant-block survival and all-time infinity of the seed bank

Consider the [coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
with $c,K\in(0,\infty)$, started from $(\infty,0)$. Then for every $t>0$,

$$
\mathbb P(\underline M_t=\infty)=1,
$$

and simultaneously

$$
\mathbb P\!\left(\forall t>0,\ \underline M_t=\infty\right)=1.
$$

## Depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)

## Proof depends on

- [Coupling inequalities and monotonicity of the coloured seed-bank coalescent](coloured-seed-bank-coalescent-dominance.md)
- [Infinitely many deactivations occur before any positive time](infinitely-many-deactivations-before-any-positive-time.md)
- [Finiteness of Kingman's block count at positive times](../../partition-valued-kingman-coalescent/kingman-s-coalescent-comes-down-from-infinity.md)
- [Distribution function of an exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Independence of measurable functions of independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Hoeffding lower-tail bound for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-binomial-lower-tail.md)
- [Countable conjunction of almost-sure statements](../../../../Probability/bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md)

## Expansion

- The joint law of the dormant holding times of white blocks in a finite sample, conditional on their deactivation times.
- Prove that $\mathbb P(\underline N_t < \infty) = 1$ for every $t > 0$, for the coloured seed-bank coalescent started from $(\infty, 0)$ (stated without proof in Blath, González Casanova, Kurt and Wilke-Berenguer, 2016, proof of Theorem 4.1).

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4.1, final survival and monotonicity argument in the proof of Theorem 4.1; Definition 3.1 for the reactivation rate (misprint: the published proof text writes $e^{-ct}$ in the binomial survival step, whereas Definition 3.1 gives reactivation rate $cK$ and survival probability $e^{-cKt}$).
