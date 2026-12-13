# Node Kernel

A real-valued node kernel: for each node `i` of the next slice and each full state `z` of the
past slice, a number `K i z a` for each value `a` of node `i`. It stands for the interventional
probabilities `p_u(a | do(z))` of Albantakis et al. 2019, Eq. (1); the type does not require these
numbers to be nonnegative or to sum to one.
