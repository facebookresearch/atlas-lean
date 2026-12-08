# Allocation

The greedy fractional-knapsack allocation for sampled efficiencies `η`: with losses
`l = loss q V z η` and `C_i` the cost of region `i`, `fill` goes through the controlled regions in
increasing order of `l_i / C_i` (`ratioOrder`) with the caps `cap` and the budget, so a region with
`l_i < 0` gets `min(max(0, cap_i), max(0, B) / C_i)` of the remaining budget `B`, every other region
gets zero, and regions outside `V` get zero.
