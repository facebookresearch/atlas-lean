# Chain Formula

Chain-logic formulas over a tree iteration, with `L` on siblings and MSO on levels:
`n` free node variables over `List M` and `m` free set variables. The atoms cover the
strong iteration with the equal-level relation (prefix, successor, lifted alphabet
relations, clone, equal level). `sibL z γ σ` evaluates the `L`-formula `γ` on the letters
of the siblings `σ j` of `z`: the nodes `σ j` must be the children `z ++ [a j]`, and `γ`
holds of the letters `a` in `(M, I)`, its bound variables ranging over `M` (one letter
per sibling). `levelAll z φ` quantifies over subsets of the level of `z`.
