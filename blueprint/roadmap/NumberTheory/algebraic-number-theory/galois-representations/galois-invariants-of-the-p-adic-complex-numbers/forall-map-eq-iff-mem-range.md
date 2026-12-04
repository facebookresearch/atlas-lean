# The Ax–Sen–Tate theorem, `C ^ G_K = K`

**The Ax–Sen–Tate theorem, `C ^ G_K = K`** (Fontaine–Ouyang, Proposition 4.9, "in particular";
Brinon–Conrad, Proposition 2.1.2). Let `K` be a complete normed field and `L` an algebraically
closed field of characteristic `0` with a nonarchimedean norm, algebraic over `K`, a normed
`K`-algebra, such that every `σ ∈ Gal(L / K)` preserves the norm, and let `p` be a prime with
`‖p‖ < 1` in `L`. An element `x` of the completion `C` of `L` is fixed by the extension of every
`σ ∈ Gal(L / K)` if and only if `x` is the image of an element of `K`. For `K = ℚ_[p]` and
`L = PadicAlgCl p` the norm hypothesis holds by `spectralNorm_eq_of_equiv`; for `ℂ_[p]` the
hypothesis-free statement is `PadicComplex.forall_completionGalois_eq_self_iff_mem_range`. For a
nontrivially normed `K` with an ultrametric norm the norm hypothesis is discharged in
`AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist`.
