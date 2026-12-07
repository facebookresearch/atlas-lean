# The rule changes the call

The call `cur` at assembly position `x` is changed to `ν` when
`ν` is valid, no other entry of the pileup is valid, `ν` differs from `cur`, and every other entry
of the pileup is invalid. A valid entry always lies in the pileup (`mem_pileup_of_isValid`), so `ν`
is then the only valid entry.

## Sources

- Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (one and only one valid nucleotide, which differs from the assembly, all other nucleotides invalid).
