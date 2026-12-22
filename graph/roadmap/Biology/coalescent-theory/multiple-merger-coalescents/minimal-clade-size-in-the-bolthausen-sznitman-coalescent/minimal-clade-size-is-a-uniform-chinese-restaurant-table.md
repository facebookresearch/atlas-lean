# Minimal clade size is a uniform Chinese restaurant table

Let $(\Pi^{(n)}_t)_{t\ge0}$ be the Bolthausen–Sznitman $n$-coalescent, the $\Lambda$-coalescent on partitions of $[n] = \{1,\dots,n\}$ with $\Lambda$ uniform on $[0,1]$, and let $Y_0, Y_1, \dots$ be the successive states of its jump chain, where $Y_0$ is the partition into singletons. For an individual $I$ chosen uniformly from $[n]$, independently of the coalescent, the **minimal clade size** $X_n$ is the size of the block of $I$ in the first of the states $Y_0, \dots, Y_{n-1}$ in which $I$ is not alone, and $1$ if there is none.

For $m \ge 1$, the Chinese restaurant process $\mathrm{CRP}(m)$ seats customers $1,\dots,m$: customer $i$ sits to the left of one of the $i-1$ seated customers or at a new table, each of the $i$ options with probability $1/i$.

**Theorem (Freund–Siri-Jégousse, Theorem 2.2 of arXiv:1301.2908v2).** For $n \ge 2$, $X_n$ takes values in $\{2,\dots,n\}$ almost surely, and $X_n - 1$ has the law of the size of a uniformly chosen table of a $\mathrm{CRP}(n-1)$. Moreover

$$\frac{\log X_n}{\log n} \longrightarrow U_{[0,1]} \quad \text{in distribution as } n \to \infty,$$

where $U_{[0,1]}$ is uniform on $[0,1]$.

## Remarks

**The source's claims beyond the statement above.**

Freund and Siri-Jégousse, arXiv:1301.2908v2, Section 2: given a partition $\eta$ of $[n]$, $C_i(\eta)$ is the equivalence class containing $i \in [n]$, of size $|C_i(\eta)|$.

Freund and Siri-Jégousse, arXiv:1301.2908v2, Section 2: an external branch chosen at random, the one belonging to $I \in [n]$, itself picked at random, has length $E_n := \inf\{t \ge 0, C_I(\Pi_t^{(n)}) \ne \{I\}\}$ (display set inline).

Freund and Siri-Jégousse, arXiv:1301.2908v2, Section 2, Eq. (1): the allele $I$, picked at random, has a minimal clade of size $X_n := |C_I(\Pi_{E_n}^{(n)})|$ (display set inline).

Freund and Siri-Jégousse, arXiv:1301.2908v2, Section 2, after Eq. (1): by exchangeability, taking $I = 1$ leaves the laws of $E_n$ and $X_n$ unchanged.

Freund and Siri-Jégousse, arXiv:1301.2908v2, Section 2: Goldschmidt and Martin studied $M_n$, the total mass of those equivalence classes that do not contain 1 at the final coalescence event of the Bolthausen-Sznitman $n$-coalescent.

Freund and Siri-Jégousse, arXiv:1301.2908v2, Lemma 2.1: the process $S^{(n)} \setminus \{1\} = (S_i^{(n)} \setminus \{1\})_{i \in [\kappa_n]_0}$, listing who is related to individual 1 over time, has the same law as the process $[n] \setminus S^{(n)} = ([n] \setminus S_{\kappa_n-i}^{(n)})_{i \in [\kappa_n]_0}$ of individual 1's nonrelatives, run backwards in time.

Freund and Siri-Jégousse, arXiv:1301.2908v2, Section 2, after Lemma 2.1: by Lemma 2.1, $X_n - 1$ and $M_n$ are equal in law, both distributed like the size of a table picked uniformly in a $CRP(n-1)$.

## Sources

- F. Freund and A. Siri-Jégousse, *Minimal clade size in the Bolthausen–Sznitman coalescent*, *Journal of Applied Probability* 51 (2014), 657–668, <https://doi.org/10.1239/jap/1409932665>; preprint arXiv:1301.2908, <https://doi.org/10.48550/arXiv.1301.2908>.
- C. Goldschmidt and J. B. Martin, *Random recursive trees and the Bolthausen-Sznitman coalescent*, *Electronic Journal of Probability* 10 (2005), 718–745.
