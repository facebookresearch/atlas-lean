# Score Rows

All suffix-pair cells, longest suffix first along both axes. With `R = scoreRows σ o e`,
`R [] ys = [firstCells o e ys]`. If `rows = R xs ys`, then
`R (a :: xs) ys = nextCells σ o e a ys (rows.headD []) :: rows`. Thus row `i`, column `j`
holds the three continuation scores for `xs.drop i` and `ys.drop j` in the table `R xs ys`.
