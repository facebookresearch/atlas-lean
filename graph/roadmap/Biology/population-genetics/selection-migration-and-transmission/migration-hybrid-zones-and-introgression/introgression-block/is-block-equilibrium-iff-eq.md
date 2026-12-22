# The equilibrium is unique and explicit

Let $L \in \mathbb{N}$ be the number of loci of a
block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate, with $s > 0$ and $c \ge 0$, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers. Then $P$ is an equilibrium of the block-frequency
equation, that is, $-[s y + c(y - 1)] P(y) + 2c \sum_{y' = y + 1}^{L} P(y') + m\, \delta_{y, L} = 0$
for every $1 \le y \le L$, if and only if $P(y) = P^*(y)$ for every $1 \le y \le L$, where
$P^*(L) = m / (sL + c(L - 1))$ and, for $1 \le y < L$,

$$P^*(y) = \frac{2 c m \prod_{k = y + 1}^{L - 1} \bigl(s k + c (k + 1)\bigr)}
{\prod_{k = y}^{L} \bigl(s k + c (k - 1)\bigr)}.$$

## Sources

- derived here. C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) gives the equilibrium as equation (4) (section "X-linked introgression").
