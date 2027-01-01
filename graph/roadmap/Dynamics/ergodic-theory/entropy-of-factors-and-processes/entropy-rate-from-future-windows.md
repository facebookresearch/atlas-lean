# Entropy rate from finite future windows

Let $T:X\to X$ be a measurable map on a probability space $(X,\mathcal B,\mu)$ with $\mu(T^{-1}A)=\mu(A)$ for every $A\in\mathcal B$, and let $P$ be a finite measurable partition. For each integer $n\ge 1$, let $Q_n=\bigvee_{j=1}^n T^{-j}P$, the partition whose atoms are the nonempty intersections of one atom from each pullback $(T^j)^{-1}P$. Then the conditional entropies $H(P\mid Q_n)$, measured in nats, are nonincreasing and satisfy

$$
\lim_{n\to\infty} H(P\mid Q_n)=h(T,P),
$$

where $h(T,P)$ is the entropy rate of $P$ under $T$ in nats.

## Depends on

- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy of a transformation relative to a partition](../kolmogorov-sinai-entropy/entropy-rel.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Finer conditioning lowers partition entropy](conditioning-on-a-finer-partition.md)
- [Chain rule for entropy](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Shannon entropy as a p log p sum](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/shannon-entropy-mul-log-two.md)

## Sources

- Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires*, École normale supérieure course notes (2000–2003), [PDF](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), SHA-256 prefix edd667791e6dd12d, §9.3, Lemma 9.13, p. 90.
