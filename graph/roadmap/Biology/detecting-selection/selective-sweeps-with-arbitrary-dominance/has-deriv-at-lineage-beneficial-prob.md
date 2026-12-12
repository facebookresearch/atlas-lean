# The single-lineage probability solves the forward equation

For all `ρ` and `T` and
every continuous path `x`, `p = lineageBeneficialProb ρ T x` has `p(0) = 1` and, at every `β`,
`p'(β) = -q₃ p(β) + q₄ (1 - p(β))`, where `q₃ = coalescentRate ρ (x (T - β)) (1, 0) (0, 1)` and
`q₄ = coalescentRate ρ (x (T - β)) (0, 1) (1, 0)` are the rates of transitions 3 and 4 at
frequency `x(T - β)`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Definition 2.3.
