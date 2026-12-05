# Equilibrium state of a linear regulatory network

Let the genes be `Fin n`, let `B` be any
real matrix, read as the weights of the network (`B v u` is the weight `c_uv` of the edge `u → v`,
and `0` when there is no such edge), and let `o` be any gene, read as the root; the definition
asks neither that `B` be acyclic nor that `o` have no parents. An equilibrium state on a
probability space `(Ω, μ)` is given by exogenous variables `e : Fin n → Ω → ℝ` and expression
levels `M : Fin n → Ω → ℝ` such that

* `M v ω = ∑ u, B v u * M u ω + e v ω` for every gene `v` and every outcome `ω` (the linear
  structural equations);
* the variables `e v` are mutually independent (`iIndepFun e μ`);
* each `e v` is square-integrable (`MemLp (e v) 2 μ`);
* `μ[e v] = 0` for every `v ≠ o`.

Here `e o` is the root variable, whose law the state fixes, and `e v` for `v ≠ o` is the noise of
gene `v`.

## Sources

- A. Yambartsev et al., *Unexpected links reflect the noise in networks*, Biology Direct 11 (2016), 52, Eq. (1) and the equilibrium states it defines.
