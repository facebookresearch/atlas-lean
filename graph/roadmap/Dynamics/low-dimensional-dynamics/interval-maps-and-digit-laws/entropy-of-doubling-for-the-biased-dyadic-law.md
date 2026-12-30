# Entropy of doubling for the biased dyadic law

Let $T(x)=2x\bmod 1$ on $X=\mathbb R/\mathbb Z$, fix $0<p<1$, and put $q=1-p$. Let $\nu_p$ be the law with prescribed dyadic masses, with $p$ the probability of digit one. The deferred target is the Kolmogorov–Sinai entropy formula in nats

$$
h_{\nu_p}(T)=-p\ln p-q\ln q.
$$

## Expansion

The missing coding result concerns independent bits $(b_i)_{i\ge1}$ with probability $p$ of one. Its targets are that eventually-one sequences have probability zero, that evaluation

$$
(b_i)_{i\ge1}\longmapsto\sum_{i\ge1}b_i2^{-i}\bmod 1
$$

has law $\nu_p$, and that reduced digits give the inverse off that exceptional set and carry doubling to the left shift. The biased identification needs a source or a formal proof distinct from the uniform coding.

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [The law with prescribed dyadic masses](law-with-prescribed-dyadic-masses.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Doubling preserves the dyadic law](doubling-preserves-the-dyadic-law.md)
- [The reduced binary expansion](reduced-binary-expansion.md)
- [Bernoulli product measure on binary sequences](../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Mass of a product cylinder](../../ergodic-theory/kolmogorov-sinai-entropy/infinite-pi-cylinder-word.md)
- [Empirical means of product coordinates](../../ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md) for the exceptional sequences.
- [Pushforward of a probability measure](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Isomorphism modulo null sets](../../ergodic-theory/kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Entropy under measured isomorphism](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [Entropy of a finite Bernoulli shift](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), École normale supérieure course notes, 20 February 2010 version: E.6.34 A(5) and B(2–3), pp. 55–56, 59, for the circle law; Proposition 9.12 and the example after Theorem 9.16, pp. 89–92, for invariance under measured isomorphism and the entropy of the product shift. E.9.40, pp. 93–94, gives the coding for normalized length, not the general biased-law identification.
