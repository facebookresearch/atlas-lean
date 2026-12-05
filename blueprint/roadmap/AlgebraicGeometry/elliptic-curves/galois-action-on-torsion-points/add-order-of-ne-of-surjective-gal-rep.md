# No `p`-torsion over Galois extensions of dihedral type, from surjectivity of `galRep`

Let
`E` be an elliptic curve over `ℚ` and `p` an odd prime such that the mod `p` Galois representation
`galRep E p`, from the absolute Galois group `G_ℚ` to the group of `ℤ/pℤ`-linear automorphisms of
`E[p]`, is surjective. Let `F ⊆ ℚ̄` be a finite Galois extension of `ℚ` whose Galois group has a
commutative subgroup `A` of index at most `2`. Then no point of `E(F)` has order `p`.

This is `MetaMathlibExt.addOrderOf_ne_of_isMulCommutative_of_index_le_two` without its hypothesis
of a basis `b` of `E[p]` through which `G_ℚ` realizes all of `GL₂(ℤ/pℤ)`: since `E[p]` has
dimension `2` over `ℤ/pℤ`, any basis serves, and surjectivity of `galRep` realizes every matrix.

## Sources

- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256, Lemma 4.3 and its proof, pp. 241–242, there applied to the ring class fields `K_n`.
