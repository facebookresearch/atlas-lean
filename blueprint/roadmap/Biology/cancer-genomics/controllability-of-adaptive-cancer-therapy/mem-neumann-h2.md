# Neumann space `W`

The source's `W = {u ∈ H²(Ω) | ∂ₙu = 0 on ∂Ω}`, with weak gradient
`Du` and weak Laplacian `Lu`, encoded as `u ∈ H²(Ω)` (`CylinderSobolev.MemSobolevOn 2 2`) with
the zero normal derivative in Green's form,
`∫_Ω (Lu v + Du · Dv) = 0` for every `v ∈ H¹(Ω)` with weak gradient `Dv`.
Unlike `MathlibExt.Analysis.PDE.NeumannCylinder.MemNeumannH2` (cylinder setting), this takes
explicit `H²` witnesses `Du`, `Lu` and is applied slice-wise in time (`IsL2W`).

## Sources

- Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, §3 (the space `W`).
