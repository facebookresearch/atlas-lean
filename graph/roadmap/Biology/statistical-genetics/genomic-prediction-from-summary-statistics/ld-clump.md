# Ld Clump

Greedy LD-clumping. Sort the supplied list of SNPs by increasing GWAS $p$-value, keeping the
list order between equal $p$-values, and scan it in that order, starting from no kept SNP: SNP
$i$ is kept when $r^2_{ji} \le r^2_{\mathrm{LD}}$ for every SNP $j$ kept before it, and is
discarded otherwise. Here $r^2_{ji}$ is the squared LD between SNPs $j$ and $i$ in the training
population and $r^2_{\mathrm{LD}}$ is the clumping threshold. The result is the set of kept SNPs;
a SNP absent from the list is never kept.
