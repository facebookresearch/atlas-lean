# Superadditive sequence score

A sequence similarity score $S$ is superadditive when
aligning two concatenations scores at least as well as aligning the parts separately:
$S(u, u') + S(v, v') \le S(u v, u' v')$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Triangular inequality and optimal pair matchings" (the reason given for the triangular inequality).
