# Matched optimum is at most the free optimum

For base pairs $p \in P_A$ and
$p' \in P_B$ of a secondary structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$
(`IsStructure`, for any pairing rules and minimum loop sizes) and a sequence score with
$S_{seq}(\varepsilon, \varepsilon) = 0$, $M[p, p']$ is at most the unrestricted optimal score
$M[\bar p, \bar p']$ of the regions $a[l(p) .. r(p)]$ and $b[l(p') .. r(p')]$, which implies, by
unfolding `IsKept`, that the detection test `IsKept` holds exactly when the two are equal.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Detection of optimal pair matchings" (the overall alignment score includes both cases).
