# Is Moran Chain

A Moran chain with population size `m`: the process takes values in
`{z : ∑ i, z i = m}`, is measurable at every time, and from any history takes the
one-step transition probabilities `moranTransProb` to the moves `z - eᵢ + eⱼ` (`i ≠ j`),
staying put or making such a move almost surely. The Markov property is stated in joint
form (`P(next ∧ history) = p · P(history)`) so null histories satisfy it vacuously.
