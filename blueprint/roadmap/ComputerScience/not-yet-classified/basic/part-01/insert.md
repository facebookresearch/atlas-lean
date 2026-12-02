# Insert

`insert x t = join (split x t).1 x (split x t).2.2` (book §10.2).
The `split` result is shared with `let`.
