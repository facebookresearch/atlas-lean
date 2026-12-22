# The mean frequency of deleterious alleles at θ = 1, and its asymptotics

There is a sequence
$(\varepsilon_L)_{L \in \mathbb{N}}$ of real numbers with $\varepsilon_L \to 0$ as $L \to \infty$
such that, for every number $L \ge 1$ of loci of a block, every $s > 0$, both the selective effect
per deleterious allele and the recombination rate between adjacent loci (so $\theta = 1$), and every
migration rate $m$, the mean frequency of deleterious alleles at the explicit equilibrium is

$$\bar p = \frac{1}{L} \sum_{y = 1}^{L} y\, P^*(y) = \frac{m}{sL} \sum_{y = 1}^{L} \frac{1}{2 y - 1}
= \frac{m}{2 S} \bigl(\gamma + \log(4 L) + \varepsilon_L\bigr),$$

where $S = sL$, $\gamma$ is the Euler–Mascheroni constant, $P^*(L) = m / (sL + s(L - 1))$ and
$P^*(y) = 2 s m \prod_{k = y + 1}^{L - 1} (s k + s (k + 1)) / \prod_{k = y}^{L} (s k + s (k - 1))$
for $y \ne L$.

## Sources

- derived here. C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) states $\bar p_A \sim \frac{m_A}{2 S_A} (\gamma + \log 4L)$ for large $L$ at $\theta_A = 1$ (section "Autosomal introgression", equation (2)).
