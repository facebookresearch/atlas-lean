# Card containing fixed fin

Let `n,m : ℕ` and `t : Multiset (Fin(n+1))` satisfy `t.card ≤ n`. Then the set of length-`m`
symmetric words containing `t` has cardinality `Nat.choose (n+m-t.card) n`, including the
zero count when `m < t.card`. For the general case `t.card ≤ m`, use
`card_containing_fixed_fin_of_card_le`.
