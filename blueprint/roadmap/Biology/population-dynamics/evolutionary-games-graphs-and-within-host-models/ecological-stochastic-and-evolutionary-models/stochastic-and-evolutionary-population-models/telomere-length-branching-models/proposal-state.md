# Proposal State

Type and age after `n` proposals. At each proposal the age advances by its waiting time;
with probability `b / B` the type is drawn using `draw` and the age is reset to zero.
Under a measurable uniform sampler for the child kernel and `0 < B`, `b ≤ B`, this is
uniformization of the lineage process with jump rate `b`.
