# Merge Lo Gather Temp Entries?

Append the entries of the `count` temporary cells starting at `source` to
the accumulator `entries`; the result is `none` if one of these cells is
missing or uninitialized.  `mergeLoTempRun?` calls it with `#[]` and wraps
the result as a `SortSlice`, so the shared `gallop_right` transcription can
inspect it.
