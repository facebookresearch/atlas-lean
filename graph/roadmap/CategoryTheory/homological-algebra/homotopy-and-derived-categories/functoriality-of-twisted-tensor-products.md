# Functoriality of twisted tensor products

Let $K$ be a field, $C$ and $C'$ coaugmented dg coalgebras, $A$ and $A'$ augmented dg algebras, and $\tau\colon C\to A$ a twisting cochain. Let $\phi\colon A\to A'$ be a morphism of augmented dg algebras and $\psi\colon C'\to C$ a morphism of coaugmented dg coalgebras. Then $\phi\circ\tau\colon C\to A'$ and $\tau\circ\psi\colon C'\to A$ are twisting cochains, and

$$
\mathrm{id}_C\otimes\phi\colon C\otimes_\tau A\to C\otimes_{\phi\circ\tau}A',\qquad \psi\otimes\mathrm{id}_A\colon C'\otimes_{\tau\circ\psi}A\to C\otimes_\tau A
$$

are chain maps between the twisted tensor products, compatible with the maps $\varepsilon\otimes\varepsilon$ to $K$.

## Expansion

A good expansion first checks the statement against Chapter 2 of Loday and Vallette, where the section and page are still to be identified. It then separates the twisting cochains $\phi\circ\tau$ and $\tau\circ\psi$ from the two chain maps.

## Depends on

- [Twisted tensor product along a twisting cochain](twisted-tensor-product.md)
- [Universal twisting cochains of the bar and cobar constructions](universal-twisting-cochains.md)
- [Conilpotent coaugmented dg coalgebras](conilpotent-dg-coalgebra.md)
- [DG algebras](../../../Algebra/not-yet-classified/dgalgebra.md)

## Proof depends on

None.

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften 346, Springer, 2012, Chapter 2 (twisting morphisms and twisted tensor products), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3) (not read; unverified).
