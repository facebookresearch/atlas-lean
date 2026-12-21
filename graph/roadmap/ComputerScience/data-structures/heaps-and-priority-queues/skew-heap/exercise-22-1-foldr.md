# Exercise 22 1 foldr

For every natural number `k`, there is a list `ns` of `k` natural
numbers such that inserting its elements into the empty skew heap,
rightmost first by `List.foldr`, gives a tree of height `k`:
`ns.length = k ∧
height (List.foldr (fun a t => insert a t) .leaf ns) = k`.
For example, `ns` may be `[0, 1, …, k - 1]`, empty when `k = 0`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Exercise 22.1.)
