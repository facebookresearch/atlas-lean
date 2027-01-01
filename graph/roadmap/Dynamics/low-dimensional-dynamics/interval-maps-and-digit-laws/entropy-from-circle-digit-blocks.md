# Entropy from blocks of circle digits

Fix an integer $m\ge2$ and a Borel probability $\mu$ on $X=\mathbb R/\mathbb Z$ invariant under $T_m(x)=mx\bmod 1$. Let $\xi=\mathcal D_m(1)$. For a positive integer $n$, write $H_n=H_\mu(\mathcal D_m(n))$ for the entropy of the partition into the $m^n$ cells $D_m(k,n)=[k/m^n,(k+1)/m^n)$ with $0\le k<m^n$. Use natural logarithms, with $0\ln 0=0$.

For every such $n$ the Kolmogorov–Sinai entropy satisfies

$$
h_\mu(T_m)=h_\mu(T_m,\xi)=\inf_{r\ge1}\frac{H_r}{r}
\le \frac{H_n}{n}\le \ln m.
$$

For this $n$, equality $H_n/n=\ln m$ holds exactly when $\mu(D_m(k,n))=1/m^n$ for all integers $0\le k<m^n$.

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [Invariant probability measures](../../ergodic-theory/invariant-laws-and-extensions/invariant-probability-measures.md)
- [Measurable partition](../../ergodic-theory/kolmogorov-sinai-entropy/is-measurable-partition.md)
- [Entropy of a finite partition](../../ergodic-theory/kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy relative to a partition](../../ergodic-theory/kolmogorov-sinai-entropy/entropy-rel.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [A forward generator for circle multiplication](forward-generator-for-circle-multiplication.md)
- [Forward generator theorem](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Relative entropy rate as an infimum](../../ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/existence-of-the-entropy-relative-to-a-partition.md)
- [Finite-alphabet entropy bound](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md) in bits; here the entropy is in nats.
- [Equality for the uniform distribution](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-eq-logb-card-iff.md) with the same change of logarithm base.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=104), École normale supérieure course notes, 20 February 2010 version, E.10.56(1), pp. 103–104, solution on p. 104; §9.1, remark (2), p. 86, for the finite partition bound and equality case; Lemmas 9.10–9.11 and Theorem 9.16.
