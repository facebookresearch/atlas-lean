# Pileup size equals depth

If every read with an alignment covering `x` has only that
alignment, the pileup at `x` holds `d_x` entries.

## Sources

- Wick and Holt (2022), doi:10.1371/journal.pcbi.1009802, Results, "Implementation" (reads aligned to a single location contribute one unit of depth for each position they cover).
