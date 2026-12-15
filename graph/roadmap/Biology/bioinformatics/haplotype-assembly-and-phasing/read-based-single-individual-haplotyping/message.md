# Max-sum messages

$M_0 \equiv 0$ and, for each site $j$,

$$M_{j+1}(\sigma) = \max_{b \in \{0, 1\}} \max_{U \subseteq R_j \setminus R_{j+1}}
\Bigl(\sum_{i \in R_j} \log P(o_{ij} \mid r_i, h_j = b)
+ M_j\bigl((\sigma \cup U) \cap R_{j-1}\bigr)\Bigr),$$

the origins being $r_i = 1$ for $i \in \sigma \cup U$ and $r_i = 0$ for the other reads of
$R_j$. Here an assignment of origins to a set of reads is the subset of those with origin $1$:
$\sigma \subseteq R_j \cap R_{j+1}$ assigns the reads spanning $j$ and $j + 1$, $U$ the reads
spanning $j$ but not $j + 1$, and $(\sigma \cup U) \cap R_{j-1}$ is the restriction of
$\sigma \cup U$ to the reads spanning $j - 1$ and $j$, the argument of $M_j$ (for $j = 0$ it
is not used). With the sites numbered from $1$, as in the source, $M_j$ is the message from
cluster $j$ to cluster $j + 1$. Since no read spans site $m$, $M_m(\emptyset)$ maximizes over
$h_{m-1}$ and all origins of $R_{m-1}$, the source's final expression. These messages hold
log-likelihoods only: the source's first message also fixes $h_1 = 0$, its prior, where $M_1$
here maximizes over both alleles, so entries of the messages can differ from the source's; the
values at the root agree, since complementing the haplotype and all the origins leaves every
factor of the likelihood unchanged (`likelihood_not`).
