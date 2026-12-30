# Census weights and migration balance

Let $S$ be a nonempty finite set of demes. Treat the fixed census sizes $N_i$ as positive real
masses measured in gene copies. For distinct $i,j\in S$, let $m_{ij}\ge 0$ be the real fraction
of the census of $i$ sent to $j$.
Write $O_i$ and $I_i$ for the outgoing and incoming amounts:

$$
O_i=N_i\sum_{j\ne i}m_{ij},\qquad I_i=\sum_{j\ne i}N_jm_{ji}.
$$

Assume $O_i\le N_i$ and $I_i\le N_i$ for every $i$. Model migration as replacement at fixed
census sizes: immigrants fill $I_i$ places in deme $i$ and local copies fill the remaining
$N_i-I_i$ places. The backward migration matrix $P=(p_{ij})$ therefore has entries

$$
p_{ij}=\frac{N_jm_{ji}}{N_i}\quad(i\ne j),\qquad p_{ii}=1-\frac{I_i}{N_i}.
$$

With $w_i=N_i/\sum_{k\in S}N_k$, the census frequency $\sum_i w_i x_i$ is unchanged by
$x\mapsto Px$ for every allele frequency vector $x\in[0,1]^S$ if and only if migration is
balanced at every deme: $O_i=I_i$ for all $i$. This is precisely the condition for redistribution
of the original copies alone to preserve every deme size.

For a source–sink pair, take any backward migration matrix on $S=\{1,2\}$ with
$p_{12}=0$ and $0<p_{21}\le 1$. The only nonnegative weights summing to one that conserve a
frequency for every $x$ are $(1,0)$: migration conserves the source frequency $x_1$, not the
census frequency for any $N_1,N_2>0$.

## Depends on

- [Backward migration and conserved frequencies](backward-migration-and-conserved-frequencies.md)

## Proof depends on

No additional prerequisites.

## Sources

The census-weight criterion and the source–sink case are derived here.

For the backward migration matrix and the definition of conservative migration:

- T. Nagylaki, The strong-migration limit in geographically structured populations, J. Math. Biol. 9 (1980), 101–114. <https://doi.org/10.1007/BF00275916>
