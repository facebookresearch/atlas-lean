# The Ax–Sen–Tate theorem, `C ^ G_K = K`, for a complete field of characteristic `0` and residue characteristic `p`, with no norm hypothesis

**The Ax–Sen–Tate theorem, `C ^ G_K = K`, for a complete field of characteristic `0` and
residue characteristic `p`, with no norm hypothesis**
(J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, Proposition 4.9, (4.5) in
characteristic `0`, §4.1, p. 91, proof pp. 91–92; O. Brinon and B. Conrad, *CMI summer school
notes on p-adic Hodge theory*, Proposition 2.1.2 for `H = G_K`, p. 12). Let `K` be a complete
nontrivially normed field of characteristic `0` with an ultrametric norm, let `p` be a prime with
`‖p‖ < 1` in `K`, and let `L` be an algebraically closed normed field that is a normed
`K`-algebra, algebraic over `K` (so `L` is an algebraic closure of `K` and its norm is the spectral
norm). An element `x` of the completion `C` of `L` is fixed by the extension `Completion.map σ` of
every `σ ∈ Gal(L / K)` if and only if `x` is the image of an element of `K`. This is
`AxSenTate.forall_map_eq_iff_mem_range` with its norm hypothesis discharged by
`NormedAlgebra.norm_algEquiv`.

Comparison with the sources: `L` is the algebraic closure `K̄` of `K` (equal to its separable
closure, as `K` has characteristic `0`), `UniformSpace.Completion L` is the field `C` of the
sources, the completion of `K̄`, and `Completion.map σ` is the extension of `σ ∈ G_K` to `C` by
continuity (Fontaine–Ouyang, the paragraph before Question 4.8, p. 91; Brinon–Conrad, the
paragraph before Proposition 2.1.2, p. 12). Fontaine–Ouyang state the result for any complete
nonarchimedean field `K`, Brinon–Conrad for a `p`-adic field `K` (their Definition 1.3.1:
characteristic `0`, complete for a discrete valuation, with perfect residue field of
characteristic `p`), which satisfies the hypotheses here. The valuation need not be discrete nor
the residue field perfect. Not covered: Fontaine–Ouyang's case of characteristic `p` (where
`C ^ G_K` is the completion of the perfect closure of `K`), and in characteristic `0` a field `K`
of residue characteristic `0`, where no prime has `‖p‖ < 1`.
