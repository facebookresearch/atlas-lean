# Matched score is the constrained optimum

For base pairs $p = (l, r) \in P_A$ and
$p' = (l', r') \in P_B$ of a secondary structure $P_A$ of $a$ and a secondary structure $P_B$ of
$b$ (`IsStructure`, for any pairing rules and minimum loop sizes) and a sequence score with
$S_{seq}(\varepsilon, \varepsilon) = 0$, $M[p, p']$ is the largest score of an alignment of the
regions $a[l .. r]$ and $b[l' .. r']$ that matches $p$ with $p'$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsections "Preliminaries and definitions" (the definition of $M[p^A, p^B]$) and "Detection of optimal pair matchings" (its decomposition into $S_{str}(p^A, p^B)$ and the optimal score of the enclosed regions).
