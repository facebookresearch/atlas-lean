# The output of the difference adversary `B_H`

**The output of the difference adversary `B_H`** (Boneh and Shoup, proof of Theorem 7.9). On
the forgery `(m, (r, v))` and the list of answered tagging queries `(mⱼ, (rⱼ, vⱼ))`, in order,
it is the triple `(mⱼ, m, vⱼ - v)` for the first entry with `rⱼ = r` and `mⱼ ≠ m`, the pair
`(mⱼ, m)` being an ordered pair of distinct messages. If there is no such entry, it is the
default triple `d`.
