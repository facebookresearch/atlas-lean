# Grouped Pasting₃ heq

Transport three already-grouped packets of a pasting.

This is the endpoint-safe companion to `fullPasting₂_heq`: a caller may group
each coherence with its adjacent non-structural cell, so no equality is needed
at the internal coherence/cell boundary. Only composition data is needed;
no identity or associativity law is assumed.
