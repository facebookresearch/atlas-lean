# Rokhlin’s inequality for partition entropy rates

Let $(X,\mathcal F,\mu)$ be a probability space and let $f:X\to X$ be measurable with $\mu(f^{-1}(E))=\mu(E)$ for every $E\in\mathcal F$. Let $P$ and $Q$ be finite partitions of $X$ into pairwise disjoint nonempty measurable cells, allowing cells of measure zero. Write $h_\mu(f,P)$ and $h_\mu(f,Q)$ for the corresponding entropy rates, and $H_\mu(Q\mid P)$ for the conditional entropy of the $Q$-cell containing a point sampled from $\mu$ given its $P$-cell. With natural logarithms for both rates and conditional entropy,

$$
h_\mu(f,Q)\le h_\mu(f,P)+H_\mu(Q\mid P).
$$

## Depends on

- [Entropy of a transformation relative to a partition](../../ergodic-theory/kolmogorov-sinai-entropy/entropy-rel.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Dynamical refinement of a partition](../../ergodic-theory/kolmogorov-sinai-entropy/iterate-join.md)
- [Entropy of a finite partition](../../ergodic-theory/kolmogorov-sinai-entropy/partition-entropy.md)

## Sources

- Frédéric Paulin, "Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables", Université Paris-Saclay, Orsay M2 lecture notes (2026–2027 preliminary version; PDF SHA-256 prefix 298a3160bf6b0828), §5.2, Proposition 5.3(4), pp. 128–129. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf
