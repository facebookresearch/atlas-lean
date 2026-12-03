# Observation Law

The broadcast observation law given the root state. At depth zero it is the
state itself; at depth `ℓ + 1` the offspring count is drawn from `offspring`
(`PMF.pure b` for fixed branching), each child draws its state through the
channel and its observation independently given the parent, and the observation
is the multiset of the children's observations.
