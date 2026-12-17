# Nat of

`nat_of bs`: the 1-based index of the trie path `bs` (least significant
bit first): `nat_of [] = 1`, `nat_of (b :: bs) = 2 * nat_of bs + bit b`.
