# Number of most closely related reference haplotypes under the Kingman coalescent

**Setting.** Let $n \ge 1$. A target haplotype, labelled $0$, and $n$ reference haplotypes, labelled $1, \dots, n$, have a genealogy at a site whose topology is a ranked labeled history of the $n+1$ leaves under *random joining*: at each step the pair of lineages that merge is uniform among all current pairs of lineages, independently of the earlier steps. Only the topology enters, not the coalescence times or any mutations. The **first partner** of the target is the other lineage in the first merger that involves the target lineage, and the **most closely related reference haplotypes** are the reference leaves descending from it. Let $U$ be their number; it is at least $1$, since the first partner is a lineage of reference leaves only.

**Theorem.** For every integer $u \ge 0$,

$$\mathbb{P}(U = u) = \begin{cases} \dfrac{4}{u(u+1)(u+2)} & 1 \le u \le n-1, \\[2ex] \dfrac{2}{n(n+1)} & u = n, \\[2ex] 0 & u = 0 \text{ or } u > n. \end{cases}$$

In particular, however large the reference panel, the target typically has only one or two equally close templates.

## Remarks

The source's claims beyond the statement above. It says that "This probability depends only the topology of the genealogy, independent from mutation events", and works with the genealogy of Kingman's coalescent, whose topology has the random-joining law (Kingman 1982); that derivation from the coalescent process is not part of the theorem above. It computes the mean from the law: "The expected number of best templates is close to 2 when the reference is large", with

$$\mathbb{E}[U] = \sum_{u=1}^{n} u\,\mathbb{P}(U = u) = \frac{2n}{n+1} \approx 2 \qquad \text{(Eq. (3), Methods, "Number of most closely related templates")}.$$

For the law it uses the probability, attributed there to Wiuf and Donnelly (1999), "that a set of $k$ lines coalesce before they coalesce with any line among the rest $n-k$", which is $q_{k,n-k} = \dfrac{2\,(k-1)!\,(n-k)!}{(k+1)\,(n-1)!}$ (Eq. (1)), and the factorisation $\mathbb{P}(U = u) = q_{u+1,\,n-u}\, q_{u,1} \binom{n}{u}$ for $u < n$ (Eq. (2)).

## Expansion

The event $\{U = u\}$ for a given set $A$ of $u$ reference leaves happens in two stages: the $u + 1$ lineages of $A$ and the target coalesce among themselves before meeting the other $n - u$ (probability $q_{u+1, n-u}$ among $n + 1$ lineages), and within that group the $u$ lineages of $A$ coalesce before meeting the target (probability $q_{u, 1} = 2/(u(u+1))$ among $u + 1$ lineages). Multiplying by the $\binom{n}{u}$ choices of $A$,

$$\binom{n}{u} \frac{2\,u!\,(n - u)!}{(u + 2)\, n!} \cdot \frac{2}{u(u + 1)} = \frac{4}{u(u+1)(u+2)}.$$

For $u = n$ only the second stage is needed, giving $q_{n,1} = 2/(n(n+1))$. The mean follows from the telescoping sum $\sum_{u=1}^{n-1} \frac{4}{(u+1)(u+2)} = 2 - \frac{4}{n+1}$, plus $n \cdot \frac{2}{n(n+1)}$.

## Sources

- Y. Si, B. Vanderwerff and S. Zöllner, "Why are rare variants hard to impute? Coalescent models reveal theoretical limits in existing algorithms", Genetics 217 (2021), iyab011, <https://doi.org/10.1093/genetics/iyab011> (PMC8049559); preprint bioRxiv (2021), Methods Section 2.1, Eqs. 1–3, <https://doi.org/10.1101/2020.08.10.245043>.
