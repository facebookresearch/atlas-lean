# Invar

The `BraunArray` invariant (book §11.3): the tree is Braun and `n` is its
numNodes. The ADT specifications in Figures 11.1 and 11.4 are universals over
arrays satisfying this invariant — not just over `BraunArray.ofList`-built
ones — so the `*_invar` theorems below prove them in that generality.
