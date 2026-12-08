# Rec Local Type

Recursive local type over peers `P`, payload sorts `S` and labels `L`: `RecType`
with action heads `(direction, peer, payload)` and choice heads `(direction, peer)`; the
direction is `true` for a send or a select and `false` for a receive or a branch.
