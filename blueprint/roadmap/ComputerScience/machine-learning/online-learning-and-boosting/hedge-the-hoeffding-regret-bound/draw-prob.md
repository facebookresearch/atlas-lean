# The probability of a sequence of draws

Fix the loss vectors in advance (an oblivious
adversary) and positive initial weights. A learner that follows one expert per round, drawn from
Hedge's normalized weights, draws the experts `i₁, …, i_T` with probability
`∏_t (w_t(i_t) / ∑_j w_t(j))`: with the losses fixed, the weights do not depend on the draws, so
the draws are independent across rounds. A single fixed loss list does not in general describe an
adaptive adversary, whose later losses may depend on earlier draws. A list of draws of the wrong
length gets `0`.
