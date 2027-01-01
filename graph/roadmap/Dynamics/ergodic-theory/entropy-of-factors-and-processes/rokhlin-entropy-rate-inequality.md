# Rokhlin’s entropy-rate inequality

Let $T:X\to X$ be a measurable map on a probability space $(X,\mathcal B,\mu)$ with $\mu(T^{-1}A)=\mu(A)$ for every $A\in\mathcal B$. For finite measurable partitions $P$ and $Q$, let $h(T,P)$ and $h(T,Q)$ be their entropy rates, and let $H(P\mid Q)$ be the conditional entropy of their atom labels in the indicated order. In nats,

$$
h(T,P)-h(T,Q)\le H(P\mid Q).
$$

## Depends on

- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy of a transformation relative to a partition](../kolmogorov-sinai-entropy/entropy-rel.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Finer conditioning lowers partition entropy](conditioning-on-a-finer-partition.md)
- [Chain rule for entropy](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Shannon entropy as a p log p sum](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/shannon-entropy-mul-log-two.md)

## Sources

- Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires*, École normale supérieure course notes (2000–2003), [PDF](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), SHA-256 prefix edd667791e6dd12d, §9.4, Proposition 9.14(2), p. 90.
