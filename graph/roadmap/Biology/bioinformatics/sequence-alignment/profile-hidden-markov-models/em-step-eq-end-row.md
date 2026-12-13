# Em Step eq end Row

On finite state and symbol types with decidable equality, suppose the initial probabilities and
all transition and emission probabilities are strictly positive and each distribution sums to one.
For one sequence $x_0, \dots, x_T$ with $T > 0$ and every symbol observed, its Baum–Welch step at
any state $i$ normalizes the sweep's transition END row over nonzero outgoing edges and its emission
END row over all symbols. The initial estimate normalizes forward times backward weight at time
zero. Source: Churbanov and Winters-Hilt (2008), parameter updates.
