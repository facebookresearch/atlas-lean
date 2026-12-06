# One max-sum message value, with its cost

Given the table `prev` of the previous
message $M_j$, the value $M_{j+1}(\sigma)$: the maximum over the alleles $b$ and the
$U \subseteq R_j \setminus R_{j+1}$ of the site score (`siteScoreTimed`) plus
$M_j((\sigma \cup U) \cap R_{j-1})$, read from `prev`, at a cost of one unit per candidate
$(b, U)$ for that read, the addition and the comparison.
