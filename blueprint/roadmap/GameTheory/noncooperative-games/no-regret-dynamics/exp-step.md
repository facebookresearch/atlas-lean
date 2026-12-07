# Exponential fitness step

For a fitness function `f`, a step `η` and a state `p`, freeze
the fitness `f p`, apply the Hedge update `Cslib.MachineLearning.Hedge.update` with rate `η` and
losses `-f p`, and divide by the total weight. For every `p` this is
`p_i exp (η f_i(p)) / ∑ j, p_j exp (η f_j(p))`, with Lean's division by `0` giving `0`
(`expStep_apply`); for `p` in the simplex the denominator is positive (`sum_mul_exp_pos`).
