# Exactness of the extended Amitsur complex for faithfully flat ring maps

For every faithfully flat homomorphism of commutative rings $R \to A$ and every $R$-module $M$, the extended Amitsur cochain complex $0 \to M \to A \otimes_R M \to A^{\otimes 2} \otimes_R M \to \cdots$ is exact in every degree.

Let $R \to A$ be a homomorphism of commutative rings, and let $(A/R)_\bullet$ be the cosimplicial $R$-algebra with $(A/R)_n = A^{\otimes_R (n+1)}$ for $n \ge 0$ and coface maps $\delta_j^n \colon A^{\otimes_R (n+1)} \to A^{\otimes_R (n+2)}$ inserting $1$ in the $j$-th tensor factor ($0 \le j \le n+1$). For any $R$-module $M$, form the extended Amitsur cochain complex

$$0 \longrightarrow M \xrightarrow{\;d^{-1}\;} A \otimes_R M \xrightarrow{\;d^0\;} A^{\otimes_R 2} \otimes_R M \xrightarrow{\;d^1\;} A^{\otimes_R 3} \otimes_R M \longrightarrow \cdots,$$

where $d^{-1}(m) = 1 \otimes m$ and $d^n = \sum_{j=0}^{n+1} (-1)^j (\delta_j^n \otimes \mathrm{id}_M)$ for $n \ge 0$.

**Lemma.** If $R \to A$ is faithfully flat, then for every $R$-module $M$ the extended Amitsur cochain complex above is exact in every degree $n \ge -1$.

When $R \to A$ admits an $R$-algebra section $\sigma \colon A \to R$, the map $M \to (A/R)_\bullet \otimes_R M$ is a homotopy equivalence of cosimplicial $R$-modules with contracting homotopy

$$h^n(a_0 \otimes \dots \otimes a_{n+1} \otimes m) = \sigma(a_0) a_1 \otimes a_2 \otimes \dots \otimes a_{n+1} \otimes m.$$

For a general faithfully flat map $R \to A$, base change along $R \to A$ produces $A \to A \otimes_R A$ with multiplication section $a \otimes a' \mapsto a a'$, and faithful flatness reflects exactness.

## Expansion

Statement prerequisites:

- [Cech exact](../../../RingTheory/modules/the-initial-tensor-ech-sequence-for-a-faithfully/cech-exact.md)
- [Cocycle condition for descent data](../../../RingTheory/modules/descent-coface-maps/cocycle.md)

Proof prerequisites:

- [Cech exact](../../../RingTheory/modules/the-initial-tensor-ech-sequence-for-a-faithfully/cech-exact.md)
- [Cocycle condition for descent data](../../../RingTheory/modules/descent-coface-maps/cocycle.md)
- [Faithfully flat descent for algebras](../../../RingTheory/modules/bijective-tensor-product-equalizer-of-fa.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 023L](https://stacks.math.columbia.edu/tag/023L)) and Lemma ([Tag 023M](https://stacks.math.columbia.edu/tag/023M)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Lemma 4.22, p. 81.
