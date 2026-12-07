# Prior Weight

The unnormalized prior weight of a trajectory `x`: the product over the epochs `i` of
`A s i (x i) (x (i + 1))` when `x 0 = present` and `x K = 0`, and `0` otherwise. The table `A` is
indexed by selection coefficient and epoch, and may be a discretized additive-selection
Wright–Fisher transition law in backward time; `likelihood` divides by `priorNormalizer`.
