# Number of most closely related reference haplotypes under random joining

**Setting.** Let $n \ge 1$. A target haplotype, labelled $0$, and $n$ reference haplotypes, labelled $1, \dots, n$, have a genealogy at a site whose topology is a ranked labeled history of the $n+1$ leaves under *random joining*: at each step, conditional on the current lineages, the pair that merges is uniform among all their pairs, chosen by a fresh pair index that is independent of the earlier ones. Only the topology enters, not the coalescence times or any mutations. The **first partner** of the target is the other lineage in the first merger that involves the target lineage, and the **most closely related reference haplotypes** are the reference leaves descending from it. Let $U$ be their number; it is at least $1$, since the first partner is a lineage of reference leaves only.

**Theorem.** For every integer $u \ge 0$,

$$\mathbb{P}(U = u) = \begin{cases} \dfrac{4}{u(u+1)(u+2)} & 1 \le u \le n-1, \\[2ex] \dfrac{2}{n(n+1)} & u = n, \\[2ex] 0 & u = 0 \text{ or } u > n. \end{cases}$$

## Remarks

The count uses only merger order. The source works with the genealogy of Kingman's coalescent, whose topology has the random-joining law (Kingman 1982); the theorem above is about random joining, and the derivation of that law from the coalescent process is not part of it. The mean of the count tends to two:

$$\mathbb{E}[U] = \sum_{u=1}^{n} u\,\mathbb{P}(U = u) = \frac{2n}{n+1} \approx 2 \qquad \text{(Eq. (3), Methods, "Number of most closely related templates")}.$$

In particular, however large the reference panel, the target typically has only one or two equally close templates, which bounds how well a rare variant private to a few closely related haplotypes can be imputed.

An idealized imputation method that copies these haplotypes with equal weight imputes dosage $\hat g = j/u$ when $j$ of them carry the derived allele.

The derivation uses the probability, attributed there to Wiuf and Donnelly (1999), that $k$ specified lineages merge internally before meeting any outside lineage ($1 \le k < n$), which is $q_{k,n-k} = \dfrac{2\,(k-1)!\,(n-k)!}{(k+1)\,(n-1)!}$ (Eq. (1)), and the factorisation $\mathbb{P}(U = u) = q_{u+1,\,n-u}\, q_{u,1} \binom{n}{u}$ for $1 \le u < n$ (Eq. (2)).

## Expansion

Let $1 \le u < n$. The event $\{U = u\}$ for a given set $A$ of $u$ reference leaves happens in two stages: the $u + 1$ lineages of $A$ and the target coalesce among themselves before meeting the other $n - u$ (probability $q_{u+1, n-u}$ among $n + 1$ lineages), and within that group the $u$ lineages of $A$ coalesce before meeting the target (probability $q_{u, 1} = 2/(u(u+1))$ among $u + 1$ lineages). Multiplying by the $\binom{n}{u}$ choices of $A$,

$$\binom{n}{u} \frac{2\,u!\,(n - u)!}{(u + 2)\, n!} \cdot \frac{2}{u(u + 1)} = \frac{4}{u(u+1)(u+2)}.$$

For $u = n$ only the second stage is needed, giving $q_{n,1} = 2/(n(n+1))$. The mean follows from the telescoping sum $\sum_{u=1}^{n-1} \frac{4}{(u+1)(u+2)} = 2 - \frac{4}{n+1}$, plus $n \cdot \frac{2}{n(n+1)}$.

## Sources

- Y. Si, B. Vanderwerff and S. Zöllner, "Why are rare variants hard to impute? Coalescent models reveal theoretical limits in existing algorithms", Genetics 217 (2021), iyab011, <https://doi.org/10.1093/genetics/iyab011> (PMC8049559); preprint bioRxiv (2021), Methods Section 2.1, Eqs. 1–3, <https://doi.org/10.1101/2020.08.10.245043>.
