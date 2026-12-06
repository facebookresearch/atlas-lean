# Consensus Dec

A bitstring is accepted exactly when it decodes to an instance satisfying `WithinBudget`.
A failed decode is rejected. Different bitstrings decoding to the same instance have the same
answer; the decoder does not require them to be the encoder's spelling.
