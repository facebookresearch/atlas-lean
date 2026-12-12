# Copy-number threshold for rescue by plasmid heterozygosity

**Model.** Each bacterial cell carries $n \ge 1$ plasmid copies, of which $i \in \{0,\dots,n\}$ carry a mutant allele. A cell of type $i$ divides at rate $\lambda_i = 1 + s_i$ and dies at rate $1$; before division its plasmids are replicated to $2n$ copies and split into two daughters with $n$ copies each, uniformly at random.
- *Regular replication*: every copy is duplicated once, so the $2n$ copies contain $2i$ mutants, and a daughter receives $j$ mutants with hypergeometric probability $\binom{2i}{j}\binom{2n-2i}{n-j}\big/\binom{2n}{n}$.
- *Random replication*: copies to be replicated are drawn one at a time uniformly from the current pool (a Pólya urn), then the $2n$ copies are split as above.

Under the *dominant* fitness function (heterozygote advantage), both homozygotes have $s_0 = s_n = s_{\min}$ and every heterozygote $1 \le i \le n-1$ has $s_i = s_{\max}$, with $-1 < s_{\min} < 0 < s_{\max}$. Lineages are followed in discrete generations: a cell reproduces before dying with probability $\rho_{\rm hom} = (1+s_{\min})/(2+s_{\min})$ or $\rho_{\rm het} = (1+s_{\max})/(2+s_{\max})$, and $Q_i$ is the extinction probability of the lineage of one type-$i$ cell. Let $s^* = 2/(2n-3)$ with regular replication and $s^* = 4n/(2n^2 - 3n - 1)$ with random replication.

**Theorem.**
1. For every heterozygous type $0 < i < n$, the lineage of one type-$i$ cell has positive probability of establishment, $1 - Q_i > 0$, if and only if $s_{\max} > s^*$.
2. The establishment probability $P_{\rm est}$ of a new mutation arising at a cell division is positive if and only if $n \ge 2$ and $s_{\max} > s^*$. Here $P_{\rm est} = 1 - Q_1$ (a single-mutant cell, Eq. (4)) under regular replication, and $P_{\rm est}$ is given by Eq. (5) of Dewan and Uecker (2025) under random replication (accounting for replication and segregation of the novel mutant plasmid during its first generation).
3. For a homozygous wild-type population of initial size $N_0 > 0$ declining at rate $|s_{\min}|$ and a per-copy mutation rate $u > 0$, the rescue probability $P_{\rm rescue} = 1 - \exp\big(-\int_0^\infty u\,n\,P_{\rm est}\,(1 + s_{\min})\,N_0 e^{s_{\min} t}\,dt\big)$ of independent rare mutations is

$$P_{\rm rescue} = 1 - \exp\!\Big(-\,u\,n\,N_0\,\frac{1 + s_{\min}}{|s_{\min}|}\,P_{\rm est}\Big),$$

   and it is positive if and only if $n \ge 2$ and $s_{\max} > s^*$.
4. For $n = 2$ the thresholds are $s_{\max} > 2$ (regular) and $s_{\max} > 8$ (random); both decrease strictly in $n \ge 2$ and tend to $0$ as $n \to \infty$.
5. Under random replication and for $n \ge 2$, all heterozygous types become equally abundant on average: for heterozygous $i$ and $j$, the share of type $j$ among the mean numbers of heterozygous cells in generation $k$ of the lineage of one type-$i$ cell tends to $1/(n-1)$ as $k \to \infty$.

## Remarks

The source's claims beyond the statement above.

- For random replication it states that "in the long term limit, the heterozygote types are all equally abundant" (Dewan and Uecker 2025, Section "Critical values of n and $s_{\max}$", Theorem 2), without restricting the claim to mean numbers.

## Expansion

Embed the process in discrete generations: a type-$i$ cell reproduces before dying with probability $\rho_i$ and then yields two daughters, so the mean offspring matrix is $m_{ij} = 2\rho_i\,P(i \to j)$, where $P(i \to j)$ is the probability that a given daughter has $j$ mutant copies. By the extinction criterion for multitype Galton–Watson processes (no final classes), establishment is possible exactly when the spectral radius of $M$ exceeds $1$. Homozygous types produce only homozygous offspring and are eventually lost, so only the heterozygote block $\{1,\dots,n-1\}$ matters, and there every row is multiplied by the same factor $2\rho_{\rm het}$. The threshold therefore reduces to computing the largest eigenvalue of the heterozygote block of $P(i \to j)$, which combinatorial identities give in closed form; the condition $2\rho_{\rm het}\cdot(\text{that eigenvalue}) > 1$ rearranges to the stated bounds. For $n = 2$ and regular replication, a heterozygote gives each daughter one mutant copy with probability $4/6$, so the condition is $\tfrac43\rho_{\rm het} > 1$, i.e. $s_{\max} > 2$. The rescue formula integrates the Poisson rate $u\,n\,P_{\rm est}\,\lambda_0 N_0 e^{s_{\min}t}$ of successful mutations over time.

## Sources

- I. Dewan, H. Uecker, "Evolutionary rescue of bacterial populations by heterozygosity on multicopy plasmids", Journal of Mathematical Biology (2025), Eqs. (1)–(2), (6)–(9), Theorems 1–2, Proposition 1 and Lemma 1, <https://doi.org/10.1007/s00285-025-02182-4>, PMCID PMC11799102.
