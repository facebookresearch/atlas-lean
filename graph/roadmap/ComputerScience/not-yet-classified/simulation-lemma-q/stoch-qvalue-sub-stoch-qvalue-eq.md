# The simulation lemma

**The simulation lemma** (AJKS Lemma 2.2): if the MDPs `M` and `M'` have the same rewards,
then for every stationary stochastic policy `π`, as vectors on state-action pairs,
`Q^π_M - Q^π_{M'} = γ (I - γ P^π_{M'})⁻¹ (P_M - P_{M'}) V^π_M`.
