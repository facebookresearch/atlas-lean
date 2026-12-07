# Dominated matchings (Lemma 1)

Let $p^* = (l^*, r^*)$, $p = (l, r)$ and
$\chi = (l_\chi, r_\chi)$ be nested, $l^* \le l \le l_\chi$ and $r_\chi \le r \le r^*$, and likewise
$p^{*\prime}$, $p'$, $\chi'$ in $b$. Write $p_\alpha = (l^*, l - 1)$, $p_\beta = (l, l_\chi - 1)$,
$p_\delta = (r_\chi + 1, r)$, $p_\varepsilon = (r + 1, r^*)$, $p_\lambda = (l^*, l_\chi - 1)$ and
$p_\theta = (r_\chi + 1, r^*)$ for the pseudo pairs of the regions between them, scored by
`regionScore`, and let $m$ be any score for the part $(\chi, \chi')$ (the source's
$M[p_\chi, p_{\chi'}]$, for a matched pair or a pseudo pair). For a superadditive sequence
score, if $M[p_\beta, p_{\beta'}] + m + M[p_\delta, p_{\delta'}] \ge M[p, p']$ then
$M[p_\lambda, p_{\lambda'}] + m + M[p_\theta, p_{\theta'}] \ge M[p_\alpha, p_{\alpha'}] + M[p, p']
+ M[p_\varepsilon, p_{\varepsilon'}]$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Triangular inequality and optimal pair matchings": Lemma 1.
