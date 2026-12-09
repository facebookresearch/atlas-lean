# Positive-degree continuous cohomology of a profinite group with discrete coefficients is torsion

**Positive-degree continuous cohomology of a profinite group with discrete coefficients is
torsion.** Let `G` be a compact, zero-dimensional (for example profinite) topological group and `A`
a discrete `G`-module over a commutative topological ring `k`, that is, a topological
representation with the discrete topology whose stabilizers are open. Then every class `x` of
`Hⁿ⁺¹(G, A)` is killed by a positive integer `m`. The class `x` is inflated from
`Hⁿ⁺¹(G ⧸ U, A^U)` for an open normal subgroup `U` (`bijective_directLimitInflation`), and
`G ⧸ U` is finite, so `m = Nat.card (G ⧸ U)` (`card_nsmul_eq_zero`).

J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Corollary 4.3, p. 88: "For
every profinite group G and discrete G-module M, H^r(G, M) is a torsion group for all r > 0.
PROOF. Each of the groups H^r(G/H, M^H), r > 0, is torsion (see 1.31)."
