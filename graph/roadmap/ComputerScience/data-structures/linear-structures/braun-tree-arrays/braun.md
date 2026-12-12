# Braun

`braun t`: `t` is a Braun tree. `Leaf` is Braun; a node is Braun
when its children are Braun and their sizes satisfy
`numNodes l = numNodes r ∨ numNodes l = numNodes r + 1` (the left child has as many
elements as the right, or one more).
