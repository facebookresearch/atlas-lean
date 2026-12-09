# Loop score

Given a similarity score $S_{seq}$ of two sequences and a list of
corresponding cut points $(c_1, c'_1), \ldots, (c_k, c'_k)$, the loop score of the regions
$[s, t)$ of $a$ and $[s', t')$ of $b$ is the sum of $S_{seq}$ over the corresponding loop
regions $a[s .. c_1 - 1]$ and $b[s' .. c'_1 - 1]$, then $a[c_1 + 1 .. c_2 - 1]$ and
$b[c'_1 + 1 .. c'_2 - 1]$, and so on, up to $a[c_k + 1 .. t - 1]$ and $b[c'_k + 1 .. t' - 1]$.
Empty loop regions are scored too.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Preliminaries and definitions": the second term of Equation (1).
