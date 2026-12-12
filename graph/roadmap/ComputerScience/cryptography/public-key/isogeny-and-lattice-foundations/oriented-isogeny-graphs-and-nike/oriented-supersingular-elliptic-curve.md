# Oriented supersingular elliptic curve and primitive orientation

Given an imaginary quadratic field $K$ and an order $\mathcal{O} \subseteq K$, a $K$-orientation on a supersingular elliptic curve $E/\overline{\mathbb{F}}_p$ is an embedding $\iota : K \hookrightarrow \operatorname{End}^0(E)$; it is a primitive $\mathcal{O}$-orientation when $\iota(K) \cap \operatorname{End}(E) = \iota(\mathcal{O})$.

Let $p$ be a prime, let $E$ be a supersingular elliptic curve over $\overline{\mathbb{F}}_p$, and let $\operatorname{End}^0(E) = \operatorname{End}(E) \otimes_{\mathbb{Z}} \mathbb{Q} \cong B_{p, \infty}$ be its endomorphism algebra. Let $K$ be an imaginary quadratic field that embeds into $B_{p, \infty}$ (equivalently, $p$ does not split in $K$).

1. A **$K$-orientation** on $E$ is an injective $\mathbb{Q}$-algebra homomorphism $\iota : K \hookrightarrow \operatorname{End}^0(E)$.
2. For an order $\mathcal{O} \subseteq K$, an **$\mathcal{O}$-orientation** is a $K$-orientation $\iota$ such that $\iota(\mathcal{O}) \subseteq \operatorname{End}(E)$.
3. An $\mathcal{O}$-orientation $\iota$ is **primitive** if $\iota(K) \cap \operatorname{End}(E) = \iota(\mathcal{O})$; the unique order $\mathcal{O} = \iota^{-1}(\operatorname{End}(E))$ is called the **primitive order** of $(E, \iota)$.

Two $K$-oriented curves $(E, \iota)$ and $(E', \iota')$ are isomorphic if there is an isomorphism $\alpha : E \xrightarrow{\sim} E'$ satisfying $\iota' = \alpha \circ \iota \circ \alpha^{-1}$. Every non-scalar endomorphism $\theta \in \operatorname{End}(E) \setminus \mathbb{Z}$ induces a canonical $K$-orientation on $E$ for $K = \mathbb{Q}(\theta)$ whose primitive order contains $\mathbb{Z}[\theta]$.

## Depends on

- [Supersingular elliptic curves and isogenies](../supersingular-isogenies-and-quaternion-orders/supersingular-curves.md)
- [The Deuring correspondence between supersingular curves and maximal orders](../supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)

## Proof depends on

None.

## Sources

- L. Colò and D. Kohel, "Orienting supersingular isogeny graphs", *Journal of Mathematical Cryptology* **14** (2020), 414–437, [doi:10.1515/jmc-2019-0034](https://doi.org/10.1515/jmc-2019-0034), Section 3 (Definitions 3.1–3.3).
- H. Onuki, "On oriented supersingular elliptic curves", *Finite Fields and Their Applications* **69** (2021), 101777, [doi:10.1016/j.ffa.2020.101777](https://doi.org/10.1016/j.ffa.2020.101777), Section 3.
