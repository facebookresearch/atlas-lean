# Domination through matched pairs

For a secondary structure $P_A$ of $a$ and a secondary
structure $P_B$ of $b$ (`IsStructure`, for any pairing rules and minimum loop sizes) and a
sequence score with $S_{seq}(\varepsilon, \varepsilon) = 0$: if base pairs $\chi \in P_A$
strictly inside $p$ and $\chi' \in P_B$ strictly inside $p'$ satisfy
$M[p_\beta, p_{\beta'}] + M[\chi, \chi'] + M[p_\delta, p_{\delta'}] \ge M[p, p']$ with the
matched score $M[\chi, \chi']$, then the matching of $p$ and $p'$ is dominated, through the
pseudo pairs at the positions of $\chi$ and $\chi'$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Triangular inequality and optimal pair matchings" (the condition of Lemma 1, where $p_\chi$ may be a base pair or a pseudo base pair).
