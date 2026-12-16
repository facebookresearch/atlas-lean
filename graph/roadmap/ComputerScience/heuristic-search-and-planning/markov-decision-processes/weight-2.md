# First-hit path weight

Multiply the successive transition probabilities, using the
scheduler on the prefix through the current state to choose each action. The empty product
for a length-zero path is `1`.
