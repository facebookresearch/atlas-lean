# Optimal alignments use only kept matchings

For a superadditive sequence score, a
secondary structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any
pairing rules and minimum loop sizes), every matched pair $(p, p')$ of an optimal alignment of
two regions passes the detection test $M[\bar p, \bar p'] \le M[p, p']$. Otherwise replacing the
matched pairs inside $p$ and $p'$, with $(p, p')$ itself, by an optimal alignment of the regions
they close would raise the score.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsections "Triangular inequality and optimal pair matchings" (only optimal pair matchings need to be referenced) and "Detection of optimal pair matchings".
