# Transition update

Let states and symbols be finite with decidable equality. For a nonnegative HMM with unit-sum
initial distribution, transition rows and emission rows, observations through $x_T$ of positive
likelihood, and a state $i$ with positive total END count on its nonzero outgoing edges, dividing
each transition END entry by that total gives the posterior-mean Baum–Welch ratio over all
destinations. The entries are nonnegative, sum to one, and vanish on forbidden edges. Source:
Churbanov and Winters-Hilt (2008), Methods, transition update after Eq. (4).
