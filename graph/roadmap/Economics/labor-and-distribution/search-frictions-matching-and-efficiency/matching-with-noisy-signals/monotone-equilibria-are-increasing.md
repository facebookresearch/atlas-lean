
# Monotone equilibria are increasing

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), let $(\hat\theta^*(y), \hat\omega^*(x))$ be a nontrivial matching equilibrium in reservation-signal strategies in which $\hat\theta^*$ and $\hat\omega^*$ are monotone functions. Then $\hat\theta^*$ and $\hat\omega^*$ are both nondecreasing.

## Depends on

- [Marriage market with noisy signals](marriage-market-with-noisy-signals.md)

## Proof depends on

- [Optimal acceptance follows a reservation signal](optimal-acceptance-follows-a-reservation-signal.md): a proof prerequisite.
- [Matching equilibria are equilibria of a Bayesian game](matching-equilibria-are-equilibria-of-a-bayesian-game.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- a man's best response to a nondecreasing women's strategy is nondecreasing, and symmetrically, by the single crossing property of the payoffs that the source verifies in the proof of its Theorem 1, inequalities (13) and (14) (proof obligation);
- if $\hat\omega$ is nonincreasing and nontrivial, then the man's interior threshold solves the source's (33),

    $$\delta = \int_{\hat\theta}^{\bar\theta} a(\theta, y)\,(\gamma(\theta, y)/\gamma(\hat\theta, y) - 1)\, m(\theta)\, d\theta,$$

    which has a unique solution, and the right side is nondecreasing in $y$; writing the difference (34) as the triple integral (36) and pairing the terms with $s > t > r$ with those with $s > r' > t'$, $r' = t$, $t' = r$, shows it is nonnegative, so $\hat\theta$ is nondecreasing (proof obligation);

- combining the two steps, a nonincreasing nontrivial strategy of one side leads to a nondecreasing best response of the other side and back, so in a nontrivial monotone equilibrium both strategies are nondecreasing (proof obligation).

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.3, Proposition 5 and its proof (pp. 98–100), with the single crossing verification in the proof of Theorem 1 (pp. 92–95).
