# The total rate in closed form

From a state with `s` species carrying `a₁, …, a_s` gene
lineages the chain jumps at rate `s.choose 2 + c ∑_i a_i.choose 2`: each of the `s.choose 2`
pairs of species merges at rate `1`, and in each species each of the `a_i.choose 2` pairs of
gene lineages merges at rate `c`.
