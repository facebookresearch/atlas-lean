# List size ind

Strong induction on lists of nodes by `sizeHpList`: for
`P : List (Hp α) → Prop`, if `step` proves `P hs` for every `hs` from
`∀ hs' : List (Hp α), sizeHpList hs' < sizeHpList hs → P hs'`, then `P hs`
for the given `hs : List (Hp α)`. There is no ordering, invariant, or
relationship premise between `hs'` and `hs` beyond the strict node-count
inequality.
