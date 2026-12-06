# Likelihood factor of one clone

For a rate `a`, times `t`, sampling time `H`, a node `i`
and the list `l = (σ_{i,1}, …, σ_{i,d})` of its children in birth order, the factor
`(∏_{j=1}^{d} a² Δ_j e^{-a Δ_j}) · a e^{-a (H - t_{σ_{i,d}})}`, `Δ_j = t_{σ_{i,j}} - t_{σ_{i,j-1}}`,
of clone `i` in Eq. 1, with `σ_{i,0} = i` and `σ_{i,d} = l.getLastD i` (which is `i` when
`d = 0`): Erlang densities of shape `2` and rate `a` for the gaps between consecutive births and
an exponential factor for the last interval before sampling.

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 1 and the edge probabilities `p(e) = θ_k² (t_j - t_i) e^{-θ_k (t_j - t_i)}` and `p(e) = θ_k e^{-θ_k (H - t_i)}`.
