# Pass2

Combine a child list by recursion on its tail, for `[LinearOrder α]`:
`pass2 [] = none`, and `pass2 (h :: hs)` is
`some (match pass2 hs with | none => h | some h' => link h h')`.
Thus a cons case always returns `some`, with `h` as `link`'s first argument
when the tail returns a node. There is no invariant premise.
