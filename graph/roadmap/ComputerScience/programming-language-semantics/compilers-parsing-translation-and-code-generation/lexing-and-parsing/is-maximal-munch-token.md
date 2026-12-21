# Maximal-munch first token

For an ordered list `rules` of regex–label pairs,
`IsMaximalMunchToken rules w p label` holds exactly when `p` is a nonempty prefix of `w` that
matches a rule, no matching prefix of `w` is longer, and `label` belongs to the least-indexed
rule matching `p`. An empty match cannot supply a token. Rule priorities are list positions,
not an order on labels, and repeated rules or labels are allowed.

## Sources

- Egolf, Lasser, and Fisher, *Verbatim: A Verified Lexer Generator*, §II.B–C, Figs. 3–4 (`MaxPref` and `FirstToken`).
