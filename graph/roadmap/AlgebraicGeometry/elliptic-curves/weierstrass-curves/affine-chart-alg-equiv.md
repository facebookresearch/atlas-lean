# Pulling back functions along an isomorphism that fixes the point at infinity

Let `F` be
a field, let `W` and `W'` be Weierstrass curves over `F` with projective curves `E` and `E'` and
points at infinity `O = O' = [0 : 1 : 0]`, and let `φ : E' ⟶ E` be an isomorphism of schemes over
`Spec F` with `φ (O') = O`. Then `φ` restricts to an isomorphism `E' ∖ {O'} ⟶ E ∖ {O}` of the
affine charts, given by an isomorphism of `F`-algebras `A_W ≃ₐ[F] A_{W'}`, `f ↦ f ∘ φ`
(`affineChart_comp_eq`). The discriminants are not used.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter II, proof of Theorem 2.1(b), p. 50: "`f ↦ f ∘ φ` is a homomorphism `k[x, y] → k[x', y']`".
