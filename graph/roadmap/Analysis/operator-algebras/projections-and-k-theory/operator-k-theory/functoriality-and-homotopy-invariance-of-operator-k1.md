# Functoriality and homotopy invariance of operator K1

Let $A$ and $B$ be complex C-star algebras, possibly without unit, and let $\varphi \colon A \to B$ be a star homomorphism, with
[induced map](unitization-star-map.md) $\varphi^+ \colon A^+ \to B^+$ on the forced unitizations. Applying $\varphi^+$ to the entries of invertible matrices gives a
group homomorphism

$$
\varphi_* \colon K_1(A) \to K_1(B), \qquad [u] \mapsto [\varphi^+(u)]
$$

between the groups of [Stable invertible homotopy and operator K1](stable-invertible-homotopy-k1.md). One has $(\mathrm{id}_A)_* = \mathrm{id}$ and $(\psi \varphi)_* = \psi_* \varphi_*$ for a second star homomorphism
$\psi \colon B \to D$. If $\varphi, \varphi' \colon A \to B$ are
[point-norm homotopic](../homotopy/homotopic.md), then $\varphi_* = \varphi'_*$.

## Expansion

A good expansion adds the invariance of $K_1$ under stabilization by matrix algebras.

## Depends on

- [Stable invertible homotopy and operator K1](stable-invertible-homotopy-k1.md)
- [The map of unitizations induced by a star homomorphism](unitization-star-map.md)
- [Point-norm homotopy of star homomorphisms](../homotopy/homotopic.md)

## Proof depends on

- [Unitization preserves point-norm homotopy](../homotopy/unitization.md)

## Sources

- The proof is derived here. Functoriality through the unitizations is treated in 8.1.5 of B. Blackadar, *K-Theory for Operator Algebras*, second
  edition, 1998 (not read; unverified).
