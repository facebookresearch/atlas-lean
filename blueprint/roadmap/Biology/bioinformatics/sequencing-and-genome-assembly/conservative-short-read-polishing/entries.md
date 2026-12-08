# Pileup entries of an alignment

The entries that the columns `A` of an alignment give, one
for each column with an assembly letter, in order: the read letter of that column, if any, followed
by the read letters of the columns without an assembly letter that come after it, up to the next
column with an assembly letter. Columns without an assembly letter before the first one give no
entry. So an entry is one base, a short string for an insertion, or empty for a deletion.

## Sources

- Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (read nucleotides associated with an assembly position; more than one base for an insertion).
