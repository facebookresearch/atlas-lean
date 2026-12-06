# The Ax–Sen–Tate theorem for a closed subgroup, for a complete field of characteristic `0` and residue characteristic `p`, with no norm hypothesis

**The Ax–Sen–Tate theorem for a closed subgroup, for a complete field of characteristic `0` and
residue characteristic `p`, with no norm hypothesis**
(J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, Proposition 4.9, (4.4) in
characteristic `0`, §4.1, p. 91, proof pp. 91–92; O. Brinon and B. Conrad, *CMI summer school
notes on p-adic Hodge theory*, Proposition 2.1.2, p. 12). Let `K` be a complete nontrivially
normed field of characteristic `0` with an ultrametric norm, let `p` be a prime with `‖p‖ < 1` in
`K`, let `L` be an algebraically closed normed field that is a normed `K`-algebra, algebraic over
`K`, and let `H` be a closed subgroup of `Gal(L / K)` (for the Krull topology). An element `x` of
the completion `C` of `L` is fixed by the extension `Completion.map σ` of every `σ ∈ H` if and
only if `x` lies in the closure in `C` of the fixed field `L ^ H`. This is
`AxSenTate.forall_mem_map_eq_iff_mem_closure_fixedField` with its norm hypothesis discharged by
`NormedAlgebra.norm_algEquiv`.

Comparison with the sources: `L`, `UniformSpace.Completion L` and `Completion.map σ` are the
algebraic closure `K̄`, the field `C` and the action of `G_K` on `C` by continuity, as in
`AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist`; `H` is a closed subgroup of `G_K`
and `L ^ H` is the field written `L = (K^s)^H` by Fontaine–Ouyang and `L = K̄^H` by
Brinon–Conrad. Since `C` is complete, the closure of `L ^ H` in `C` is its completion, written `L̂`
in the sources, so the statement is their `C ^ H = L̂`. The hypotheses on `K` compare with the
sources as for `AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist`. Not covered:
Fontaine–Ouyang's case of characteristic `p` (completion of the perfect closure of `L ^ H`), a
field `K` of residue characteristic `0`, and Brinon–Conrad's clause for an open subgroup `H` (then
`C ^ H` is the finite extension `L ^ H` of `K`), which is not stated separately.
