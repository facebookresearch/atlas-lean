# Faithfully flat descent for modules

For any faithfully flat homomorphism of commutative rings $R \to A$, every descent datum $(N, \varphi)$ of $A$-modules is effective, and scalar extension gives an equivalence from $\mathrm{Mod}_R$ to module descent data with explicit inverse $(N, \varphi) \mapsto H^0(s(N_\bullet))$.

Let $R \to A$ be a homomorphism of commutative rings. A **descent datum for modules** relative to $R \to A$ is a pair $(N, \varphi)$ consisting of an $A$-module $N$ and an isomorphism of $A \otimes_R A$-modules

$$\varphi \colon N \otimes_R A \xrightarrow{\;\sim\;} A \otimes_R N$$

satisfying the **cocycle condition**

$$\varphi_{02} = \varphi_{12} \circ \varphi_{01} \colon N \otimes_R A \otimes_R A \longrightarrow A \otimes_R A \otimes_R N,$$

where $\varphi_{01} = \varphi \otimes \mathrm{id}_A$, $\varphi_{12} = \mathrm{id}_A \otimes \varphi$, and $\varphi_{02}(n \otimes 1 \otimes 1) = \sum a_i \otimes 1 \otimes n_i$ when $\varphi(n \otimes 1) = \sum a_i \otimes n_i$. A descent datum $(N, \varphi)$ is **effective** if it is isomorphic to the canonical descent datum $(A \otimes_R M, \mathrm{can})$ for some $R$-module $M$.

**Theorem (Grothendieck).** Let $R \to A$ be a faithfully flat homomorphism of commutative rings. Then:

1. Every descent datum $(N, \varphi)$ on modules relative to $R \to A$ is effective.
2. The scalar-extension functor $M \mapsto (A \otimes_R M, \mathrm{can})$ from $\mathrm{Mod}_R$ to the category of descent data relative to $R \to A$ is an equivalence of categories.

A quasi-inverse functor sends $(N, \varphi)$ to the equalizer $R$-module

$$H^0(s(N_\bullet)) = \{n \in N \mid 1 \otimes n = \varphi(n \otimes 1) \text{ in } A \otimes_R N\}.$$

## Depends on

- [Exactness of the extended Amitsur complex for faithfully flat ring maps](amitsur-complex-exactness-faithfully-flat.md)
- [Cocycle condition for descent data](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/descent-coface-maps/cocycle.md)
- [Faithfully flat descent for algebras](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/bijective-tensor-product-equalizer-of-fa.md)

## Proof depends on

- [Exactness of the extended Amitsur complex for faithfully flat ring maps](amitsur-complex-exactness-faithfully-flat.md)
- [Cocycle condition for descent data](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/descent-coface-maps/cocycle.md)
- [Faithfully flat descent for algebras](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/bijective-tensor-product-equalizer-of-fa.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 023G](https://stacks.math.columbia.edu/tag/023G)), Definition ([Tag 023J](https://stacks.math.columbia.edu/tag/023J)), and Proposition ([Tag 023N](https://stacks.math.columbia.edu/tag/023N)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Theorem 4.21, pp. 80–83.
- A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Lecture Notes in Math. 224, Springer, 1971, Exposé VIII, Theorem 1.1.
