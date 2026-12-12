# Reduction

The collision candidate built from a position-binding adversary against Merkle vector
commitments: on the same key and the same coins, run the adversary and apply `extract` to its
output. The candidate is returned on every run; it is a collision of the node hash whenever the
run wins (`win_implies_collision`).
