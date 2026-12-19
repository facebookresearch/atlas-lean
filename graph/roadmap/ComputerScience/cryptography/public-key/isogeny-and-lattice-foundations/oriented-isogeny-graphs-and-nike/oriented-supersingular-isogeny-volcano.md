# Volcano structure of the oriented supersingular isogeny graph

For a prime $\ell \neq p$ and imaginary quadratic field $K$, each connected component of the $K$-oriented supersingular $\ell$-isogeny graph has the structure of an infinite $(\ell + 1)$-regular isogeny volcano whose rim consists of $\ell$-fundamental primitive orders and whose descending edges increase the $\ell$-conductor by a factor of $\ell$.

Let $p$ and $\ell$ be distinct primes, and let $K$ be an imaginary quadratic field in which $p$ does not split. For a $K$-oriented supersingular curve $(E, \iota)$ and an $\ell$-isogeny $\phi : E \to E'$, the induced $K$-orientation on $E'$ is $\phi_* \iota = \frac{1}{\ell} \phi \circ \iota \circ \hat{\phi}$.

Let $\mathcal{O}$ and $\mathcal{O}'$ be the primitive orders of $(E, \iota)$ and $(E', \phi_* \iota)$, respectively. Then exactly one of three relations holds:

1. **Horizontal:** $\mathcal{O}' = \mathcal{O}$.
2. **Ascending:** $[\mathcal{O}' : \mathcal{O}] = \ell$ (the conductor drops by a factor of $\ell$).
3. **Descending:** $[\mathcal{O} : \mathcal{O}'] = \ell$ (the conductor increases by a factor of $\ell$).

Let $f$ be the conductor of $\mathcal{O}$ in $\mathcal{O}_K$. Every connected component of the $K$-oriented supersingular $\ell$-isogeny graph $\mathcal{G}_\ell(K, p)$ is an **infinite volcano**:

- At the **rim** ($\ell \nmid f$), there are $0$ ascending edges, $1 + \left(\frac{\Delta_K}{\ell}\right)$ horizontal edges, and $\ell - \left(\frac{\Delta_K}{\ell}\right)$ descending edges (where $\left(\frac{\Delta_K}{\ell}\right)$ is the Kronecker symbol).
- At **depth $h \ge 1$** ($\ell^h \parallel f$), there is precisely $1$ ascending edge (pointing toward the rim), $0$ horizontal edges, and $\ell$ descending edges (ignoring the finitely many curves with extra automorphisms when $\Delta_\mathcal{O} \in \{-3, -4\}$).

## Depends on

- [Oriented supersingular elliptic curve and primitive orientation](oriented-supersingular-elliptic-curve.md)
- [Supersingular l-isogeny graphs](../supersingular-isogenies-and-quaternion-orders/supersingular-isogeny-graph.md)
- [Isogeny volcano](../../../../../AlgebraicGeometry/elliptic-curves/isogeny-volcanoes/isogeny-volcano.md)

## Proof depends on

- [Oriented supersingular elliptic curve and primitive orientation](oriented-supersingular-elliptic-curve.md)
- [Isogeny volcano](../../../../../AlgebraicGeometry/elliptic-curves/isogeny-volcanoes/isogeny-volcano.md)

## Expansion

Break down into: (1) index relation $[\mathcal{O} : \mathcal{O} \cap \mathcal{O}'] \in \{1, \ell\}$ from $\ell \operatorname{End}(E) \subseteq \hat{\phi}\operatorname{End}(E')\phi$; (2) counting $\ell$-isogenies fixing $\mathcal{O}$ via ideals of norm $\ell$ in $\mathcal{O}$ (giving $1 + (\Delta_K/\ell)$ at the rim and $0$ below); (3) uniqueness of the ascending $\ell$-isogeny below the rim and infinite descent without a floor (unlike ordinary volcanoes over finite fields).

## Sources

- L. Colò and D. Kohel, "Orienting supersingular isogeny graphs", *Journal of Mathematical Cryptology* **14** (2020), 414–437, [doi:10.1515/jmc-2019-0034](https://doi.org/10.1515/jmc-2019-0034), Proposition 3.4 and Section 4.
- H. Onuki, "On oriented supersingular elliptic curves", *Finite Fields and Their Applications* **69** (2021), 101777, [doi:10.1016/j.ffa.2020.101777](https://doi.org/10.1016/j.ffa.2020.101777), Proposition 4.1.
