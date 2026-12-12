# Finite SLD derivations

The derivations of `Q₀` from `P`, built step by step: each step
starts from the last query (`Q₀` at first) and is a valid SLD step. Its input clause is variable
disjoint from `Q₀` and from the input clauses and substitution variables of all earlier steps,
including variables no longer in the current query.
