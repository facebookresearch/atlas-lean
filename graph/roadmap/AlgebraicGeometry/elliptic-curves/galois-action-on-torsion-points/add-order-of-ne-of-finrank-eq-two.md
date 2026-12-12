# No point of order `p` over a quadratic field

Let `W` be a Weierstrass curve over `ℚ` and
`p` an odd prime such that, for a basis `b` of the `p`-torsion `W[p]` over `ℤ/pℤ`, every
`g ∈ GL₂(ℤ/pℤ)` is the matrix in `b` of the action of some element of the absolute Galois group of
`ℚ` on `W[p]`, as in `addOrderOf_ne_of_isMulCommutative_of_index_le_two`. Then for every quadratic
field `K ⊆ ℚ̄` (`[K : ℚ] = 2`), no point of `W(K)` has order `p`.

The source assumes `W` is an elliptic curve; the proof does not use it.

## Sources

- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256, §2, p. 237 ("By our hypothesis on $\mathbb{Q}(E_p)$, the group $E(K)$ contains no $p$-torsion"), for the imaginary quadratic field `K` of the text; the Galois group of a quadratic field has order `2`, so its trivial subgroup is abelian of index `2`.
