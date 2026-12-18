# Active Row Idx active Row Fun

`activeRowIdx` is a left inverse to `activeRowFun`. This is the same identity as
`activeRowIdx_activeRow`, stated for the raw function; both are kept as simp lemmas because simp
does not rewrite the bundled embedding `activeRow i` to `activeRowFun i`.
