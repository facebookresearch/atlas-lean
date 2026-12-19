# Equilibria on a prescribed allele support satisfy a linear system

**Lemma (Felsenstein, Section II.9, pp. 101–102, equations (II-121)–(II-126)).** Let $W=(w_{ij})$ be a symmetric $n\times n$ matrix of positive genotype viabilities. For an allele-frequency vector $p$ with $p_i\ge 0$ and $\sum_i p_i=1$, the diploid selection update is

$$F_i(p)=\frac{p_i(Wp)_i}{p^\top Wp}.$$

Fix a nonempty subset $S$ of $\{1,\ldots,n\}$ and a reference allele $r\in S$. The equilibria whose positive coordinates are exactly those in $S$ are the vectors obtained by setting $p_i=0$ for $i\notin S$ and $p_j=x_j$ for $j\in S$, where the $x_j$ are positive solutions of

$$\sum_{j\in S}(w_{ij}-w_{rj})x_j=0\quad(i\in S\setminus\{r\}),\qquad \sum_{j\in S}x_j=1.$$

At equilibrium, canceling $p_i$ in the update for each present allele shows that all present alleles have the same marginal fitness. Conversely, if those marginal fitnesses agree, their frequency-weighted average $p^\top Wp$ equals that common value. The update then leaves every present allele unchanged and every absent allele at zero.

## Depends on

- [Mean fitness stays positive under diploid selection](diploid-mean-fitness-diploid-select-pos.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section II.9, pp. 101–102, equations (II-121)–(II-126), especially the subsection “Equilibrium.”
