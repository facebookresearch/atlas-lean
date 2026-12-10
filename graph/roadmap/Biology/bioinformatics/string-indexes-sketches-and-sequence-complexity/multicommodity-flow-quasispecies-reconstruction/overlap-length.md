# Overlap length

`overlapLength A i = (A i).stop - (A (i + 1)).start + 1`, the number of
genome positions shared by the amplicons `A i` and `A (i + 1)` when
`(A (i + 1)).start ≤ (A i).stop` (natural-number subtraction).

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (`l_{i,i+1} = end(A_i) - start(A_{i+1}) + 1`).
