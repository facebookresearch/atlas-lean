# Complete invariant of the relative structure of an alternative splicing event

The AS code
is a complete invariant of the relative structure of an event: its site types and the transcript of
each site, up to exchanging the transcripts. Let `run₁` be an AS event of transcripts `S₁` and `T₁`
(with virtual sites `lo₁`, `hi₁` and flanks `b₁`, `e₁`), and let `run₂` be an AS event of
transcripts `S₂` and `T₂` (with virtual sites `lo₂`, `hi₂` and flanks `b₂`, `e₂`). Then
`asCode S₁ T₁ run₁ = asCode S₂ T₂ run₂` exactly when the two runs have the same list of site types
and the list of memberships `s ∈ S₁` along `run₁` equals either the list of memberships `s ∈ S₂`
along `run₂` or the list of memberships `s ∈ T₂` along `run₂`, the second case being the first
with the two transcripts of the second event exchanged.

## Sources

- Michael Sammeth, Sylvain Foissac, Roderic Guigó, "A General Definition and Nomenclature for Alternative Splicing Events", PLoS Comput. Biol. 4(8): e1000147 (2008), doi:10.1371/journal.pcbi.1000147, Results, "A Flexible Code for Alternative Splicing Events".
