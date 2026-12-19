# Degree isomorphism for a matroid with an order filter

Let $M$ be a loopless matroid of rank $r+1$ on a finite nonempty set $E$, and let $P$ be an order filter of its nonempty proper flats. Write $P(M)$ for all nonempty proper flats and $\Phi_{P^c}$ for the composite of the flip pullbacks along a chain from $P$ to the full filter $P(M)$ adding one flat at a time, with the identity for an empty chain. It is independent of the chain. On degree $r$ the composite

$$
A^r(M,P)\xrightarrow{\Phi_{P^c}}A^r(M)\xrightarrow{\deg_M}\mathbb Z
$$

is an isomorphism, denoted by $\deg_P$. Here $\deg_M$ assigns $1$ to the product of flat variables along each length-$r$ flag, including the empty product for $r=0$. Use the same notation after extending scalars to $\mathbb R$.

## Expansion

Split off surjectivity of the sum of the pullback and Gysin maps in Proposition 6.10 (pp. 417–420), the vanishing of its Gysin terms in top degree and the comparison with the empty and full filters in Corollary 6.11. Keep track of the integral normalization before extending scalars.

## Depends on

- [Chow ring of a matroid with an order filter](chow-ring-of-an-order-filter.md)
- [Pullback across a matroidal flip](pullback-across-a-matroidal-flip.md)
- [The Chow ring $A^*(M)_\mathbb{R}$ of a matroid](../chow-ring.md)
- [Degree map of a matroid of rank $r + 1$](../is-degree-map.md)

## Proof depends on

- [The degree map of a matroid](../exists-unique-is-degree-map.md)
- [Integral degree and maximal flags in the full filter](integral-degree-of-the-full-filter.md): use the integral generator in the full filter at the end of the chain; the real degree alone does not imply integral generation.
- [Vanishing above the top degree for an order filter](vanishing-above-the-matroid-top-degree.md): apply to the contraction to eliminate the Gysin terms in degree $r$.

## Sources

- K. Adiprasito, J. Huh and E. Katz, [*Hodge theory for combinatorial geometries*](https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n2-p01-p.pdf), Annals of Mathematics 188 (2018), 381–452, Definition 6.9 and the paragraph following, p. 416 (chain independence), Corollary 6.11, p. 417 (top pullback), Definition 5.9 and Proposition 5.10, pp. 407–408 (normalization and isomorphism), §8.2, p. 440 (composite).
