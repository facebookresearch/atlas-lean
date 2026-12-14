# Law of the least element of a random subset

Let a random subset $R$ of
$\{0, \dots, n - 1\}$ contain each $i$ independently with probability $p_i \in [0, 1]$. Then $i$ is
the least element of $R$ with probability $p_i \prod_{j < i} (1 - p_j)$, and $R$ is empty with
probability $\prod_j (1 - p_j)$.

## Sources

- derived here. For $p_j = \mu l_j$, the first part is the probability, given by I. Jurić, S. Aeschbacher and G. Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016) e1006340, Methods ("Model"), that the $i$-th nearest exon of length $l_i$ holds the nearest selected site.
