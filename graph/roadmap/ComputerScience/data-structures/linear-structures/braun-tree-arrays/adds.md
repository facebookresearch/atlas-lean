# Adds

`adds xs n t`: For each successive entry `x`, call `update1 x i` on
the current tree with `i = n+1, n+2, …`. This appends to the represented list
when `braun t` and `n = numNodes t` (book §11.3; `adds` in
`Array_Braun.thy`). The book's `array xs` is `(adds xs 0 ⟨⟩, |xs|)`
(see `BraunArray.ofList_eq_adds`).
