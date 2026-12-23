# Multiple merger in the limit of a single hard sweep

Fix an integer $k\geq 2$. For integers $N$ with $2N-1\geq k$, consider the [logistic sweep](../sweep-traj.md) of a favored allele $B$ from frequency $1/(2N)$ to $1-1/(2N)$ in a population of $2N$ chromosomes. Let $s>0$ be the selection coefficient and $r$ the recombination probability per generation between the selected locus and a neutral locus.

At the [end of the sweep](../sweep-duration.md), sample $k$ distinct chromosomes at random from those carrying $B$. As in the [joint escape law for a logistic sweep](escape-from-a-sweep-by-recombination.md), count the distinct ancestors of their neutral copies at the start of the sweep. Denote this count by $A_k$.

Allow $r$ and $s$ to vary with $N$. Suppose that as $N\to\infty$,

$$\frac{r\log(2N)}{s}\longrightarrow a\in[0,\infty),\qquad s(\log N)^2\longrightarrow\infty.$$

Then $A_k$ converges in distribution to the number of blocks produced by a single merger trial with $p=e^{-a}$. Start with $k$ singletons and mark each independently with probability $p$. The marked lineages are those trapped by the sweep. Merge all marked lineages into one block and leave the others as singletons. With zero or one mark the partition is unchanged.

In particular, for two sampled lineages the probability $p_{22}=\Pr(A_2=2)$ of distinct ancestry satisfies

$$p_{22}\longrightarrow 1-p^2.$$

## Depends on

- [Logistic trajectory of a selective sweep](../sweep-traj.md)
- [Duration of a logistic sweep between two frequencies](../sweep-duration.md)

## Proof depends on

- [Joint escape of sampled lineages from a selective sweep](escape-from-a-sweep-by-recombination.md)

## Sources

- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), 2nd ed., Springer (2008), author's final version, §6.5, pp. 228–231 (logistic model), p. 233, Theorem 6.17 and the two-lineage case immediately following it, and §6.6, p. 235 (the partition $\Pi_1$).
