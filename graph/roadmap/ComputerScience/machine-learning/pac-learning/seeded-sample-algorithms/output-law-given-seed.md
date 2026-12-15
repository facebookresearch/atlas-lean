# Output law given a seed

For each fixed seed, draw an `m`-sample i.i.d. from `D`
and then draw from `A.outputKernel` at that seed and sample. The resulting output laws
form a Markov kernel from the seed space to the output space.
