# Semisimplification with the same characteristic polynomials

Let `G` be a group, `k` a field
and `ρ` a representation of `G` on a finite-dimensional `k`-vector space `V`. Then there is a
semisimple representation `σ` of `G` (`Representation.IsSemisimpleRepresentation`) on a
finite-dimensional `k`-vector space `W` with `dim W = dim V` and
`det(X - σ(g)) = det(X - ρ(g))` (`LinearMap.charpoly`) for every `g ∈ G`.

The proof is the standard Jordan–Hölder argument, by induction on `dim V`: a `G`-stable subspace
`U` with `0 ≠ U ≠ V` gives the direct sum of semisimple representations for `U` and `V ⧸ U`, and the
characteristic polynomial of a map preserving `U` is the product of those on `U` and on `V ⧸ U`. The
statement gives only a semisimple `σ` of the same dimension with the same characteristic polynomial
at every `g`; in the classical construction `σ` is the semisimplification of `ρ`, the direct sum of
its composition factors, which is not proved here.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §6.12, p. 523 ("Soit φ la semi-simplifiée de $\tilde\rho_\lambda$").
