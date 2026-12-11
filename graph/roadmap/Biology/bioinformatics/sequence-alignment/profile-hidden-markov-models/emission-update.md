# Emission update

Let states and symbols be finite with decidable equality. For a nonnegative HMM with unit-sum
initial distribution, transition rows and emission rows, observations through $x_T$ of positive
likelihood, and a state $i$ with positive total emission END count, dividing each emission END entry
by that total gives its posterior-mean Baum–Welch ratio. The entries are nonnegative and sum to one.
No transition count or symbol coverage is required. Source: Churbanov and Winters-Hilt (2008),
Methods, emission update after Eq. (6).
