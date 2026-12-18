# Hp

A nonempty pairing-heap node over `α : Type u`.

The sole constructor is `Hp.mk : α → List (Hp α) → Hp α`. In
`Hp.mk x hs`, `x` is the stored root value and `hs` is the list of child
nodes. The type imposes no ordering, nonemptiness condition on `hs`, or
heap invariant.
