# Probability of a specified coarsening under uniform box filling

**Lemma (Möhle–Sagitov, §1, p. 1548, equation (3), and §5, pp. 1558–1559).** Fix integers $L\ge n\ge1$ and partitions $\xi$ and $\eta$ of $\{1,\ldots,n\}$ with $b$ and $a$ blocks, respectively. Assign each block of $\xi$ independently and uniformly to one of $L$ boxes, merging blocks assigned to the same box. The probability of obtaining $\eta$ is $(L)_a/L^b$ if $\eta$ is a coarsening of $\xi$ (every block of $\xi$ lies in a block of $\eta$), and zero otherwise. Here $(L)_a=L(L-1)\cdots(L-a+1)$.

## Proof depends on

- [Counting injective maps into a finite set](../card-injective-mem.md)

## Expansion

Merging cannot split a block of $\xi$, so a partition that is not a coarsening is impossible. For a coarsening $\eta$, an assignment yields $\eta$ exactly when it is constant on the blocks of $\xi$ within each block of $\eta$, with distinct box labels for distinct blocks of $\eta$. Thus the favorable assignments are in bijection with the injective maps from the $a$ blocks of $\eta$ to the $L$ box labels. There are $(L)_a$ such maps among the $L^b$ equally likely assignments of the original $b$ blocks. This also counts the diagonal case $\eta=\xi$, when all $b$ box labels must be distinct. Each assignment yields exactly one partition, so the probabilities for a fixed $\xi$ sum to one.

## Sources

- M. Möhle and S. Sagitov, “A classification of coalescent processes for haploid exchangeable population models,” *Annals of Probability* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761>. Section 1, p. 1548, before and in equation (3), sets up the specified-coarsening transition; §5, p. 1558, describes uniform parent choice, and p. 1559 identifies the strict-coarsening entry $(L)_a/L^b$ with the corresponding Wright–Fisher ancestral transition.
