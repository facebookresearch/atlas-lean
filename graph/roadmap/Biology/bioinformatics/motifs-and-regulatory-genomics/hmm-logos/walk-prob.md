# Weight of a walk through a profile HMM

A walk from the begin state to the end state
is given by the list `w` of the types of the states it visits after the begin state: a state of
type `M` or `D` is at the node after the current one, a state of type `I` at the current node. Its
weight is the product of the transition weights `trans k s t` along the walk and of the weight
`stop s` of the exit from its last state, of type `s`, to the end state when that state is at
node `L`, and `0` otherwise. Emission weights do not enter.

## Sources

- Schuster-Böckler, Schultz and Rahmann (2004), Background: a path through the main model from the begin state to the end state follows the transition probabilities.
