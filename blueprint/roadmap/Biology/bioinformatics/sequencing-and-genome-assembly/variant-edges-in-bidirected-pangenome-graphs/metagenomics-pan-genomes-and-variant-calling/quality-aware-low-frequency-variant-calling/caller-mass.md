# Caller Mass

Masses computed by adding one trial at a time at the front of the vector: the empty
vector has mass `1` at `0` and `0` elsewhere; for `p : Fin (N + 1) → ℝ`, the mass at `0` is
`1 - p 0` times the mass of `Fin.tail p` at `0`, and the mass at `j + 1` is `p 0` times the
mass of `Fin.tail p` at `j` plus `1 - p 0` times its mass at `j + 1`. The recursion is defined
for every real `p`; its values are probabilities only when each `p i` lies in `[0, 1]`.
