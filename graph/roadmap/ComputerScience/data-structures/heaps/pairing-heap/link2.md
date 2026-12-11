# Link2

With `[LinearOrder α]`, for every `x : α`, `lx : List (Hp α)`, and
`h : Hp α`,
`link (.mk x lx) h = match h with
| .mk y ly => if x < y then .mk x (.mk y ly :: lx)
  else .mk y (.mk x lx :: ly)`.
(Archive of Formal Proofs, `link2`.)
