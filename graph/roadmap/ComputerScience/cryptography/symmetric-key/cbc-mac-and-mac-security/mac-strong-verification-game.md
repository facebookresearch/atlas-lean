# Mac Strong Verification Game

The strong MAC experiment with verification queries: sample `k ← S.gen` and coins
`r ← A.coins`, and run `A.forge r`, answering signing queries with tags sampled from `S.tag k`
and verification queries with `S.verify k`. The experiment outputs `true` when some
verification query accepts a message–tag pair that the signing oracle had not returned before
that query.
