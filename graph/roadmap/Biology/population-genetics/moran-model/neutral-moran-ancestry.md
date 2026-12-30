# Ancestral counts on the Moran pair clock

Fix integers $N\ge 1$ and $1\le n\le N$ and a real sampling time $T\ge 0$.
At time $T$ take $n$ distinct labels fixed independently of the neutral
Moran replacements on the pair clock. Trace their lineages backward.
At an arrow from $i$ to $j$, a lineage at $j$ moves to $i$ and joins any
lineage already there. Write $A_t$ for the number of distinct lineages
$t$ time units before sampling, for $0\le t\le T$, with $A_0=n$.

Each specified pair of current lineages merges at rate $1$. The count is
a pure-death Markov chain: with $a\ge 2$ lineages its only jump is to $a-1$
at rate $\binom a2$. State $1$ absorbs, including when $N=1$. Its row
generator $D_N$ is the restriction of Kingman's block-counting generator
$G_N$ to $\{1,\ldots,N\}$; the extra state $0$ in $G_N$ is never visited
from a positive start.

## Depends on

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [Kingman's block-counting generator](../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)

## Proof depends on

- [The neutral Moran partition kernel per step for $N\ge 2$](moran-model-genealogy-per-step-c-2-n-2-and-time.md)
- [Poisson thinning](../../../Probability/point-processes/poisson-processes/thinning-2.md)

## Sources

- R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, §1, (1.8)–(1.9) and the count rates on p. 4 ($\beta=N/2$), Example 2.2 and Proposition 2.3 (backward arrows), §4, (4.3)–(4.4) and Remark 4.2 ($u=e=\beta=0$, $\gamma=N/2$, $c=1/2$ in the coalescing process).
- R. Gallager, [*Discrete Stochastic Processes*, MIT 6.262, Spring 2011, Chapter 2](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap02/), §2.3.2, p. 85 (two directions of an unordered pair).
