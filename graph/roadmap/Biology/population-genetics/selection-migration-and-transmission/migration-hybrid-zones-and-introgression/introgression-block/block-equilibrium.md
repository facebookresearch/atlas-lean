# Explicit equilibrium block frequencies

Let $L \in \mathbb{N}$ be the number of loci of a
block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate. The explicit equilibrium is
$P^*(L) = m / \bigl(sL + c(L - 1)\bigr)$ and, for $y \ne L$,

$$P^*(y) = \frac{2 c m \prod_{k = y + 1}^{L - 1} \bigl(s k + c (k + 1)\bigr)}
{\prod_{k = y}^{L} \bigl(s k + c (k - 1)\bigr)},$$

an empty product being $1$.

## Sources

- introduced here, for the equilibrium block frequencies of C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) (section "X-linked introgression", equation (4)), which are stated there for $1 \le y \le L$, in terms of $m/s$ and $\theta = s/c$, as the equilibrium of the X-linked equation (3a), which has the form of equation (1).
