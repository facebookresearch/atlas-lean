# By Cutoff

Benjamini–Yekutieli step-up cutoff for $m = M(M - 1)$ increasingly sorted p-values `orderedP`,
$M$ being the number of cortical patches, at FDR level $q$: the largest $(k + 1) q / (m H_m)$ over
$k < m$, with $H_m = 1 + 1/2 + \dots + 1/m$, that is at least the $(k + 1)$-th smallest p-value
$\mathrm{orderedP}(k)$, or $0$ when there is none.
