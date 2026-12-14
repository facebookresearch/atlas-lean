# Exercise 22 1

For every natural number `k`, there is a list `ns` of `k` natural
numbers such that inserting its elements into the empty skew heap one
by one, first element first by `List.foldl`, gives a tree of height
`k`: `ns.length = k ∧
height (List.foldl (fun t a => insert a t) .leaf ns) = k`.
For example, `ns` may be the decreasing list `[k - 1, …, 1, 0]`,
empty when `k = 0`, in which each insertion is a new minimum.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Exercise 22.1.)
