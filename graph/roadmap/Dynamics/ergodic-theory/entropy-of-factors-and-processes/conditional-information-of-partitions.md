# Conditional information of finite partitions

Let $P$ and $Q$ be finite measurable partitions of a probability space $(X,\mathcal B,\mu)$. The conditional information $I_{P\mid Q}$ is defined up to equality almost everywhere: on each intersection $C\cap D$ with $C\in P$, $D\in Q$, and $\mu(C\cap D)>0$, set

$$
I_{P\mid Q}(x)=-\ln\left(\frac{\mu(C\cap D)}{\mu(D)}\right).
$$

Values on null intersections can be set to zero.

## Depends on

- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md)

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires*, École normale supérieure course notes (2000–2003), [PDF](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), SHA-256 prefix edd667791e6dd12d, §9.1, p. 85.
