# Refined incompatibility and the pairwise homoplasy index

For a finite alignment
with at least one sampled sequence and at least two informative sites, construct the joint
maximum-parsimony scores over trees containing every sampled taxon exactly once. Both sites
share a topology, and their mutation counts are added. The score is at least the sum of their
observed state counts minus two. Its excess is nonnegative, vanishes exactly for compatible
characters, and is the minimum homoplasy count among histories without recombination.
For characters encoded by two distinct states, zero excess is also equivalent to the absence
of the existing four-gamete condition.

Retain exactly the informative sites in alignment order. For nonnegative window width `w`
in bases and informative proportion `q = n / m`, use the explicit page refinement
`k = min (max (floor (w * q)) 1) (n - 1)`. Then `1 ≤ k < n`, and the PHI formula is the
mean of the refined incompatibility matrix over pairs at distance at most `k`. Their count
is `∑ d ∈ Icc 1 k, (n - d) = k * (2*n - k - 1) / 2`.

A small PHI relative to the distribution obtained by uniformly permuting informative-site
order indicates greater local compatibility and provides evidence of recombination. This is
a qualitative interpretation, without a specified significance threshold or testing algorithm.

## Sources

- T. C. Bruen, H. Philippe and D. Bryant, "A Simple and Robust Statistical Test for Detecting the Presence of Recombination", Genetics 172 (2006), 2665–2681. https://doi.org/10.1534/genetics.105.048975
