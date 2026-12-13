# Counter Game

The counter-stateful MAC forgery experiment. At counter `i`, the signing oracle samples
`t` from `S.tag k (m, i)`, returns `(i, t)`, and increments the counter. Verification of
`(i, t)` uses `S.verify k (m, i) t`; a winning message must never have been signed.
