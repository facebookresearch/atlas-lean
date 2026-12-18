# Jiang-Li approximability of shortest common supersequences and longest common subsequences

For many strings, the shortest common supersequence and longest common subsequence problems are hard to approximate: the first has no polynomial-time approximation scheme unless P = NP, and the second cannot be approximated within a power of the number of strings over growing alphabets.

Let $s_1,\dots,s_m$ be strings over an alphabet $\Sigma$. SCS asks for a shortest string containing every $s_i$ as a subsequence, and LCS for a longest string that is a subsequence of every $s_i$; approximation ratios are measured against the optimum length, and the alphabet is part of the input.

**Theorem (Jiang–Li, 1995).** Under the hypotheses above, SCS is MAX SNP-hard, so it has no polynomial-time approximation scheme unless $\mathrm P=\mathrm{NP}$; and there is $\delta>0$ such that LCS cannot be approximated within ratio $m^{\delta}$ in polynomial time unless $\mathrm P=\mathrm{NP}$:

$$
\mathrm{SCS}\notin\mathrm{PTAS},\qquad \mathrm{LCS}\ \text{not approximable within }m^{\delta}\qquad(\text{unless }\mathrm P=\mathrm{NP}).
$$

Both results come from gap-preserving reductions, from a MAX SNP-hard problem for SCS and from the inapproximability of maximum clique for LCS, which rests on the PCP theorem. For a fixed alphabet LCS is trivially approximable within $\lvert\Sigma\rvert$, so the LCS bound concerns alphabets that grow with the input; no special binary-alphabet claim is made here.

## Depends on

None.

## Proof depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../../../../TheoryOfComputation/pcp-and-inapproximability/pcp-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SCS and LCS of many strings and their relation to assembly-style merging.
2. Gap-preserving reductions from MAX-SNP-hard and clique-type problems.
3. Average-case analysis for random sequences.

## Sources

- [T. Jiang and M. Li, *On the Approximation of Shortest Common Supersequences and Longest Common Subsequences*, SIAM Journal on Computing (1995)](https://doi.org/10.1137/s009753979223842x)
