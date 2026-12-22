# Right side of the block-frequency equation

Let $L \in \mathbb{N}$ be the number of loci of
a block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers, $P(y)$ the frequency of introgressed fragments of
the block that carry $y$ consecutive deleterious alleles. The right side of the block-frequency
equation at $y$ is

$$-\bigl[s y + c (y - 1)\bigr] P(y) + 2 c \sum_{y' = y + 1}^{L} P(y') + m\, \delta_{y, L},$$

where $\delta_{y, L}$ is $1$ if $y = L$ and $0$ otherwise.

## Sources

- introduced here, for the right side of equation (1) of C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) (section "Autosomal introgression", equation (1)), which is stated there for $1 \le y \le L$, with the sex-averaged autosomal parameters $s_A$, $c_A$ and $m_A$, for rare introgressed blocks (almost every individual carries at most one fragment of the block) and for $sL, cL, m \ll 1$, and in the same form, with the X-linked parameters, as equation (3a) (section "X-linked introgression").
