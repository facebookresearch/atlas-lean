# Genotype Offspring Law

The law of one offspring of a population of `n` binary genotypes `z a` under the parameters
`P`: a parent `a` is chosen with probability `(1 + s)^{c_a} / ∑_b (1 + s)^{c_b}`, where `c_a` is
the number of mutated drivers of `z a`, and each of its genes is then mutated independently with
probability `u`, with no back mutation (the child's gene is `z a gene || η gene` for independent
Bernoulli(`u`) draws `η gene`).
