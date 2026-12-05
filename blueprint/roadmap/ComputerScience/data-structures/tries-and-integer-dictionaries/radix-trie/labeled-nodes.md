# Labeled nodes of a radix trie

For a list `p` and a radix trie `t`, the labeled nodes of
`t` below `p` form the list that starts with the pair `(p, t)` and continues, for each child edge
`(ℓ, t')` of the root of `t` in stored order, with the labeled nodes of `t'` below `p ++ ℓ`.
