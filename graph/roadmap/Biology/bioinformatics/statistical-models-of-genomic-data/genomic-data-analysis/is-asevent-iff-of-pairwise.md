# AS events are the variable runs between consecutive common sites

Let `lo` and `hi` be
the virtual first and last sites, and suppose that the positions along the extended transcripts
`lo :: S ++ [hi]` and `lo :: T ++ [hi]` strictly increase. Then `run` is an AS event of `S` and
`T` with flanks `b` and `e` exactly when `b` and `e` are common sites of the extended transcripts
with `b.pos < e.pos`, no common site lies strictly between them, the positions along `run`
strictly increase, the members of `run` are the variable sites of the extended transcripts
strictly between `b` and `e` (every member is one and every such site of either extended
transcript is a member), and some member of `run` is an alternative splice site of `S` and `T`.
In particular, the sites of each extended transcript in such a run, together with `b` and `e`,
form a contiguous block of that transcript.

## Sources

- Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008), doi:10.1371/journal.pcbi.1000147, Results, Definition 4 (AS event).
