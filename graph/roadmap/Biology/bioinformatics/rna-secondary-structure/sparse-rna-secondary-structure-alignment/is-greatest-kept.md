# Restricting to kept matchings is exact

For a superadditive sequence score, a secondary
structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any pairing
rules and minimum loop sizes), $M[s, t; s', t']$ is also the largest score of an alignment of
the two regions all of whose matched pairs pass the detection test
$M[\bar p, \bar p'] \le M[p, p']$: restricting the matchings to those that pass it loses no
optimal alignment.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsections "Triangular inequality and optimal pair matchings" and "Detection of optimal pair matchings".
