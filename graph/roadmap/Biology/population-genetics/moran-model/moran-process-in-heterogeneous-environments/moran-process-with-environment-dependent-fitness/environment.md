# Sites and paired rates in a Moran environment

For a population of $N \ge 1$ individuals, one per site, a Moran environment $E$ with $m$ environments consists of the following data, where $N$ and $m$ are natural numbers:

- a surjection $e$ from the sites $0,\ldots,N-1$ onto the environments $0,\ldots,m-1$;
- two functions on the environments giving a pair of positive real reproductive rates $(a_i,b_i)$ at each $i$: $a_i$ for a mutant (type $A$) and $b_i$ for a resident (type $B$).

Thus $1 \le m \le N$. Write $N_i$ for the number of sites $v$ with $e(v)=i$, so $N_i\ge 1$ and $\sum_i N_i=N$. The pair at site $v$ is $(a_{e(v)},b_{e(v)})$. Different environments may have the same rates. The [transition rule](transition.md) uses these pairs, not just the separate distributions of the two rates.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
