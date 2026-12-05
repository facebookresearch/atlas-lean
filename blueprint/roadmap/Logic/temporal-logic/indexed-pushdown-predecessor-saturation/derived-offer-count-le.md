# Derived Offer Count le

For a duplicate-free rule list of length `d` and `n` automaton states, the worklist makes
at most `d + d * ((n + 1) * n)` derived edge offers. This counts unsuccessful duplicate
conclusions as well: there are at most `d` initial pops, and each later rule, optional
intermediate state, and destination can trigger an offer at most once.
