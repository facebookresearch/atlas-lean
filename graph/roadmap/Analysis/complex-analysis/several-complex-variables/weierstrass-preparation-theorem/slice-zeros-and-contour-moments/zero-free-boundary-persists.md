# A zero-free slice boundary persists for nearby parameters

**Lemma (Lebl, §6.2, proof of Theorem 6.2.3, p. 170).** Let $n\ge1$ be an integer and let $D\subset\mathbb C$ be an open disc of positive radius centered at $0$. Let $f$ be holomorphic on an open set $U\subset\mathbb C^{n-1}\times\mathbb C$ containing $\{0\}\times\overline D$. If $f(0,\xi)\ne0$ for every $\xi\in\partial D$, then there is an open polydisc $V'\subset\mathbb C^{n-1}$ centered at $0$ such that $V'\times\overline D\subset U$ and $f(z',\xi)\ne0$ for every $(z',\xi)\in V'\times\partial D$.

## Proof

Openness of $U$ and compactness of $\overline D$ give a common parameter neighborhood on which the whole closed disc stays in $U$. By continuity of $f$, the subset of $U$ where $f$ is nonzero is open and contains $\{0\}\times\partial D$. Compactness of $\partial D$ gives a common parameter neighborhood for this boundary condition as well. Choose $V'$ inside both neighborhoods.

## Depends on

- [Open unit disc](../../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): a polydisc is a product of discs.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.2, proof of Theorem 6.2.3, p. 170, construction of the common zero-free boundary.
