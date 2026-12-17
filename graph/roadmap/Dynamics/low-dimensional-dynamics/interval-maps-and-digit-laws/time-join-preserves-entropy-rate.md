# A finite time join preserves the partition entropy rate

Let $T:X\to X$ be a measurable map preserving the probability measure $\mu$ on $(X,\mathcal B)$, and let $P$ be a finite measurable partition. For any finite measurable partition $S$ and integer $n\ge 1$, let $S^{(n)}$ have as atoms the nonempty intersections $\bigcap_{i=0}^{n-1}(T^i)^{-1}(A_i)$ with $A_i\in S$. Write $h_\mu(T,S)=\lim_{n\to\infty}H_\mu(S^{(n)})/n$, where $H_\mu(S)=-\sum_{A\in S}\mu(A)\ln\mu(A)$ and $0\ln 0=0$. For every integer $r\ge 1$, $h_\mu(T,P^{(r)})=h_\mu(T,P)$.

## Depends on

- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, Systèmes dynamiques élémentaires, École normale supérieure course notes (2000–2003), https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf (PDF SHA-256 prefix edd667791e6dd12d), Proposition 9.14(3), p. 90, forward-time assertion.
