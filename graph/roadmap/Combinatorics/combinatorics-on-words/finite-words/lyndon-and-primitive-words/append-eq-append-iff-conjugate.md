# The conjugacy equation in a free monoid

Let `x`, `y` and `z` be words (lists) over a
type `α`, with `x` nonempty. Then `x ++ z = z ++ y` if and only if there are words `u` and `v`
over `α` and a natural number `k` with `x = u ++ v`, `y = v ++ u` and
`z = (List.replicate k (u ++ v)).flatten ++ u`, that is, `z = (u v)^k u`, the concatenation of
`k` copies of `u ++ v` followed by `u`. The words `u` and `v` may be empty, and `k` may be zero.

## Sources

- R. C. Lyndon and M.-P. Schützenberger, "The equation `a^M = b^N c^P` in a free group", Michigan Mathematical Journal 9 (1962), 289–298, §2, Lemma 2 (p. 290): if `ab = bc` and `a ≠ 1`, then `a = uv`, `b = (uv)^k u` and `c = vu` for some words `u`, `v` and some `k ≥ 0`, stated there for the words of their free monoid `F`, with `1` the empty word. With `a = x`, `b = z` and `c = y` this is the forward direction; the proof here follows theirs, by induction on `|b|` from Lemma 1 (F. W. Levi's lemma: if `ab = cd` and `|a| ≤ |c|`, then `c = ae` and `b = ed` for some `e`), and the converse is a computation.
