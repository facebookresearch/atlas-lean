# Feasible solutions cover the reads

In a feasible solution of the covering program on
`forkedGraph A m` with the demands `forkedDemand A m`, if the read graph has an arc from the read
`r` of `A i` to the read `r'` of `A j`, then the outflows of `base (read i r _)` summed over the
commodities are at least `readFrequency (A i) r`, and the inflows of `base (read j r' _)` summed
over the commodities are at least `readFrequency (A j) r'`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Problem 1 and Equation (2) (the paths cover every edge `(u, v)` with frequency at least `d(uv)`).
