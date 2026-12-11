# Error model of an observed allele

For a per-base error probability $q$, the
probability $P(o = a \mid r, b)$ that a read with origin $r \in \{0, 1\}$ shows the allele
$a \in \{0, 1\}$ at a site where the haplotype $h$ carries $b$. The read comes from $h$ if
$r = 0$ and from its complement $\bar h$ if $r = 1$, so it carries $b(r) = b \oplus r$
($b$ if $r = 0$, $1 - b$ if $r = 1$); it shows that allele with probability $1 - q$ and the other
one with probability $q$. Alleles and origins $0$ and $1$ are `false` and `true`.
