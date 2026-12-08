# The candidate list produced by one run

Run the oracle machine that chooses queries
with `nextQ` and outputs with `final`, with oracle answers from `B`, query-length cap `cap`
and at most `fuel` adaptive queries, on the bitstring encoding of the unary input tapes and the
coins, starting from the empty history; then decode the output bitstring into candidates.
