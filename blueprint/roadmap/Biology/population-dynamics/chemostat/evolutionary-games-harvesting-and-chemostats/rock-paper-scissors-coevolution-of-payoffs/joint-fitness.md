# Joint Fitness

Autonomous fitness on the joint state. Both blocks have zero weighted mean, by
antisymmetry, so `Replicator.IsSolution (jointFitness n μ)` gives exactly
`xᵢ' = xᵢ ∑ⱼ Pʷᵢⱼ xⱼ` and `wᵢ' = wᵢ ∑ⱼ wⱼ (xⱼ - xᵢ)`.
The joint total frequency is two; `Replicator.IsSolution` imposes no normalization.
