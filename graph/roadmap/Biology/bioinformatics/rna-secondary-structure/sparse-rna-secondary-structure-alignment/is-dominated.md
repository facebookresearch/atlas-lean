# Dominated matching

The matching of base pairs $p$ and $p'$ is dominated when some
pseudo base pairs $\chi = (l_\chi, r_\chi)$ strictly inside $p$ and
$\chi' = (l_{\chi'}, r_{\chi'})$ strictly inside $p'$, with $l_\chi \le r_\chi$ and
$l_{\chi'} \le r_{\chi'}$, satisfy
$M[p_\beta, p_{\beta'}] + M[p_\chi, p_{\chi'}] + M[p_\delta, p_{\delta'}] \ge M[p, p']$, where
$p_\beta = (l(p), l_\chi - 1)$ and $p_\delta = (r_\chi + 1, r(p))$ (likewise in $b$) and pseudo
pairs are scored by `regionScore`. By `isDominated_of_matchedScore_le`, for a secondary
structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any pairing
rules and minimum loop sizes) and a sequence score with $S_{seq}(\varepsilon, \varepsilon) = 0$,
an inner matched pair $(\chi, \chi')$ scored by `matchedScore` dominates only when these pseudo
pairs do.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Triangular inequality and optimal pair matchings": the condition of Lemma 1.
