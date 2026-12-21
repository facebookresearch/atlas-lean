# Admixture graph of repeated pulses

For an integer $t\ge 0$ and a real proportion $m\in[0,1]$, take the finite
[admixture graph](admixture-graph.md) with root $R$, recipients $A_0,\ldots,A_t$
and donors $B_0,\ldots,B_t$, all distinct. Its parent sets and proportions are as follows:

- $R$ has no parents. Both $A_0$ and $B_0$ have just the parent $R$, with proportion $1$.
- For $1\le i\le t$, the only parent of $B_i$ is $B_{i-1}$, with proportion $1$.
- For $1\le i\le t$, the parents of $A_i$ are $A_{i-1}$ and $B_i$, with proportions $1-m$ and $m$, respectively. The parent set still contains both nodes when $m=0$ or $m=1$.

Every other proportion is zero. For $t=0$ only the root and its two children occur.
