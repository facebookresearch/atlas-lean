# Depth Tree

An optional list of consecutive-tip depths in left-to-right order. `none` denotes extinction;
`some xs` encodes `xs.length + 1` tips, so `some []` is the surviving singleton. The type
itself imposes no height bound on the list entries.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, pp. 2–4, plane order and Figure 1 (depth encoding).
