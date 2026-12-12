# Card containing fixed fin of card le

For every `n,m : ℕ` and `t : Multiset (Fin(n+1))` with `t.card ≤ m`, the number of
length-`m` symmetric words containing `t` is `Nat.choose (n+m-t.card) n`. Repeated elements
of `t` impose no bound on the alphabet size.
