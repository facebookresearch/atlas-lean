# Sensitivity of three-dimensional cellular automata is Σ⁰₃-hard

The set of three-dimensional cellular automata that are sensitive to initial conditions is $\Sigma^0_3$-hard, whereas for one-dimensional cellular automata sensitivity is a $\Pi^0_2$ property.

Sensitivity to initial conditions of a [cellular automaton on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md) is defined on the page on [sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md): some $\varepsilon > 0$ is such that every configuration has arbitrarily close configurations whose orbits eventually differ by more than $\varepsilon$, for the product-topology metric. Automata are given by their finite state set, neighborhood and local rule, and $\mathcal{S}_{ens}$ denotes the set of sensitive ones, a subset of the natural numbers under a fixed computable coding, placed in the [arithmetical hierarchy](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md).

**Theorem (Sablik and Theyssier).**

1. For one-dimensional cellular automata, the set $\mathcal{S}_{ens}$ is $\Pi^0_2$.
2. For three-dimensional cellular automata, the set $\mathcal{S}_{ens}$ is $\Sigma^0_3$-hard: the proof gives a computable many-one reduction from the $\Sigma^0_3$-complete set of Turing machines that halt on all but finitely many inputs.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [The cofiniteness index set is Σ⁰₃-complete](../../../degrees-and-hierarchies/arithmetical-hierarchy/cofiniteness-index-set-is-sigma03-complete.md)

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Propositions 11 and 12 of the section "Complexity of Sensitivity According to Dimension" (the $\Pi^0_2$ upper bound in dimension one and the $\Sigma^0_3$-hardness in dimension three) with their proofs.
