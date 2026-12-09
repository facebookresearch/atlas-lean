# Uchida's theorem for global function fields

For any two global function fields $K_1, K_2$ over finite fields, every topological isomorphism $\varphi : G_{K_1} \xrightarrow{\sim} G_{K_2}$ of absolute Galois groups is induced by a unique isomorphism $\sigma : K_2^s \xrightarrow{\sim} K_1^s$ mapping $K_2$ onto $K_1$.

Let $K_1$ and $K_2$ be global function fields (finitely generated extensions of transcendence degree $1$ over finite fields) with separable closures $K_1^s$ and $K_2^s$ and absolute Galois groups $G_{K_i} = \operatorname{Gal}(K_i^s / K_i)$.

**Theorem (Uchida).** For every continuous group isomorphism $\varphi : G_{K_1} \xrightarrow{\sim} G_{K_2}$, there exists a unique field isomorphism $\sigma : K_2^s \xrightarrow{\sim} K_1^s$ such that $\sigma(K_2) = K_1$ and

$$\varphi(g) = \sigma^{-1} \circ g \circ \sigma \qquad \text{for all } g \in G_{K_1}.$$

Together with the [Neukirch–Uchida theorem](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/neukirch-uchida.md) for number fields, this completes the birational anabelian theorem for all global fields: the absolute Galois group of a global field determines the field up to canonical isomorphism (with $\operatorname{Isom}(K_2, K_1) \xrightarrow{\sim} \operatorname{Isom}^{\mathrm{out}}(G_{K_1}, G_{K_2})$).

## Depends on

None.

## Proof depends on

- [Galois conjugacy of valuation subrings](../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/exists-alg-equiv-comap-eq-of-is-galois.md)

## Sources

- Kôji Uchida, *Isomorphisms of Galois groups of algebraic function fields*, Annals of Mathematics 106 (1977), no. 3, 589–598 ([doi:10.2307/1971069](https://doi.org/10.2307/1971069)), Main Theorem, pp. 589–598.
- Jürgen Neukirch, Alexander Schmidt, and Kay Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der mathematischen Wissenschaften 323, Springer, 2008 ([doi:10.1007/978-3-540-37889-1](https://doi.org/10.1007/978-3-540-37889-1)), Chapter XII, Theorem 12.2.2, pp. 802–810.
