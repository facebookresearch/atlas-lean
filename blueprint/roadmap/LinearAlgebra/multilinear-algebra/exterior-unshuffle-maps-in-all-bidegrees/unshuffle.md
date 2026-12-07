# Unshuffle

Let `R` be a commutative ring, `M` an `R`-module, and `p,q : ℕ`. The `R`-linear map
`unshuffle R M p q` sends an exterior word to the sum over
`Equiv.Perm.ModSumCongr (Fin p) (Fin q)`. A representative permutation `σ` contributes
`sign(σ) • (ιMulti_R(fun i ↦ w(finSumFinEquiv(σ(Sum.inl i)))) ⊗
ιMulti_R(fun j ↦ w(finSumFinEquiv(σ(Sum.inr j)))))`. The empty block has its unit wedge.
