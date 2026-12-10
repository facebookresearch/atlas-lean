# Optimal score given a matched pair

$M[p, p']$ for base pairs $p = (l, r)$ and
$p' = (l', r')$: the substitution score $S_{str}(p, p')$ plus the optimal score of the regions
$a[l + 1 .. r - 1]$ and $b[l' + 1 .. r' - 1]$ strictly inside them. By
`isGreatest_matchedScore`, for base pairs $p \in P_A$ and $p' \in P_B$ of a secondary structure
$P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any pairing rules and
minimum loop sizes) and a sequence score with $S_{seq}(\varepsilon, \varepsilon) = 0$, this is
the optimal score of the alignments of the regions closed by $p$ and $p'$ that match $p$ with
$p'$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsections "Preliminaries and definitions" ($M[p^A, p^B]$) and "Detection of optimal pair matchings" (its decomposition).
