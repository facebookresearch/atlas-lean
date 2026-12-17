# Conditional entropy bounds the difference of partition entropy rates

Let $T:X\to X$ be a measurable map preserving the probability measure $\mu$ on $(X,\mathcal B)$, and let $P,Q$ be finite measurable partitions. For a finite partition $S$ and an integer $n\ge 1$, write $S^{(n)}$ for the partition into the nonempty intersections of one atom preimage at each time $i=0,\ldots,n-1$ under $T^i$. Define $H_\mu(S)=-\sum_{A\in S}\mu(A)\ln\mu(A)$ with $0\ln 0=0$, and $h_\mu(T,S)=\lim_{n\to\infty}H_\mu(S^{(n)})/n$. Then $h_\mu(T,P)\le h_\mu(T,Q)+H_\mu(P\mid Q)$, where $H_\mu(P\mid Q)$ conditions the $P$-atom label on the $Q$-atom label under $\mu$, using natural logarithms.

## Depends on

- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, Systèmes dynamiques élémentaires, École normale supérieure course notes (2000–2003), https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf (PDF SHA-256 prefix edd667791e6dd12d), Proposition 9.14(2), p. 90.
