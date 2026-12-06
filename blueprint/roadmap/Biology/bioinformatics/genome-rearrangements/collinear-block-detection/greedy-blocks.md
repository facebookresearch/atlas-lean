# Greedy Blocks

Greedy extraction with arbitrary tie breaking: choose a highest-scoring admissible chain,
report it when its score is at least `threshold`, remove its anchors, and repeat. The empty
output means that no remaining chain meets the non-strict reporting threshold.
