# Map Statement Word

For a word triple `u = (index word ι, statement word s, rest r)`,
`mapStatementWord gw u = (ι, gw (ι, s), r)`: replace the statement word by `gw` applied
to the index word and the old statement word, keeping the index word and the remaining
input unchanged.
