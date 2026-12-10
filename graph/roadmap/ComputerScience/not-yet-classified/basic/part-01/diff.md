# Diff

`diff` (book Fig. 10.3): divide and conquer on the *second* tree,
splitting the first at each pivot. Both base cases of Fig. 10.3 are
equations, in the book's order: `diff Leaf t₂ = Leaf` comes first, so the
recursion stops as soon as a split leaves the first tree empty, and then
`diff t₁ Leaf = t₁`. Structural recursion on the second argument; the
`split` result is shared with `let`.
