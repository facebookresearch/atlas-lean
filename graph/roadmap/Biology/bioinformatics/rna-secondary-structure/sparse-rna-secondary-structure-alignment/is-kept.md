# Detection test for optimal pair matchings

The matching of $p = (l, r)$ and
$p' = (l', r')$ passes the test when $M[\bar p, \bar p'] \le M[p, p']$, where
$M[\bar p, \bar p']$, the score of the pseudo pairs at the positions of $p$ and $p'$, is the
unrestricted optimal score of the regions $a[l .. r]$ and $b[l' .. r']$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Detection of optimal pair matchings".
