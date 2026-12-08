# Posterior membership as a conditional probability

For parameters `θ`, a pattern `x` and
a partition `k`, the posterior `posterior joint θ x k = joint θ x k / ∑ k', joint θ x k'` is the
probability of `{k} ×ˢ {x}` divided by that of `univ ×ˢ {x}` under the joint law of the
partition and the pattern, `centroidBernoulliMixtureJoint θ.weight θ.centroid θ.dispersion`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Partitioning of the P/A matrix" and "Selection of the optimal number of partitions (K)" (posterior probabilities `p(z_i | X, θ̂, k)`).
