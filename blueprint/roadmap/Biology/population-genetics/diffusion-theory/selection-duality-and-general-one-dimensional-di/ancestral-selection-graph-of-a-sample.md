# Ancestral selection graph of a sample

Let $\sigma, \vartheta \ge 0$ and $\nu_0, \nu_1 \in [0, 1]$ with $\nu_0 + \nu_1 = 1$. In the diffusion limit of the [two-type Moran model](two-type-moran-model-graphical-representation.md) with selection and mutation, the ancestral selection graph of a sample of $n \ge 1$ individuals taken at time $t > 0$ is the random graph of their potential ancestral lines, constructed backward in time from $t$, without regard to types: it starts with one line for each sampled individual, and while it has $k$ lines,

- each line branches at rate $\sigma$ into two lines, the incoming branch and the continuing branch, the two potential parents at a selective reproduction event;
- each unordered pair of lines coalesces at rate $1$ into one line;
- mutation marks to type $0$ and to type $1$ are placed on each line at rates $\vartheta\nu_0$ and $\vartheta\nu_1$, without changing the lines,

all independently. Here $\sigma$ is the scaled selection coefficient of the limiting diffusion, whose selective drift is $\sigma x(1 - x)$ in the frequency $x$ of the beneficial type $0$, and time is in the units in which a pair of lines coalesces at rate $1$.

The law of this graph exists, as [Existence of the ancestral selection graph law of a sample](ancestral-selection-graph.md) states.

## Depends on

- [Graphical representation of the two-type Moran model with selection and mutation](two-type-moran-model-graphical-representation.md)

## Remarks

Its number of lines is the [ancestral selection graph line count](realized-asg-line-counting-process-countable-ctm.md), the Markov chain that jumps from $k$ to $k + 1$ at rate $\sigma k$ and from $k$ to $k - 1$ at rate $\binom k2$, whose generator is the [ancestral selection graph generator](asg-generator.md) $A_\sigma$.

In the graphical representation with $N$ individuals, the graph arises by tracing the sample back through the arrows: a neutral arrow joining two potential ancestral lines, which appears at rate $1/N$ per pair, merges them; a selective arrow from outside the current $k$ lines, which hits each line at rate $s_N(N - k)/N$, splits the line it hits into the incoming branch at its tail and the continuing branch at its tip; a selective arrow between two current lines (a collision, at rate $s_N(k - 1)/N$ per line) leaves the number of lines unchanged. With $N s_N \to \sigma$, $N u_N \to \vartheta$ and time sped up by $N$, collisions disappear and the rates become those above. The graph is traced back to time $0$, where types are assigned to its lines and propagated forward, which resolves each branching ([typed graph and true genealogy](typed-asg-and-the-true-genealogy-of-a-sample.md)); traced further back, it reaches a single line, the [ultimate ancestor](time-to-the-ultimate-ancestor-of-the-asg.md), in finite time.

## Sources

- E. Baake and A. Wakolbinger, *Lines of descent under selection*, J. Stat. Phys. 172 (2018), 156–174, <https://doi.org/10.1007/s10955-017-1921-9>, Section 3 (the ancestral selection graph of Krone and Neuhauser: incoming and continuing branches, the rates with $N$ individuals, and the diffusion limit with branching at rate $\sigma$ per line, coalescence at rate $1$ per pair and mutation at rates $\vartheta\nu_0$ and $\vartheta\nu_1$ per line). Section and page numbers as in the preprint arXiv:1710.08209v1, pp. 7–8, which was read.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §6.1.4, pp. 199–200: in the Moran model with selection, time sped up by $N$ and $\sigma = Ns$, the graph coalesces at rate $j(j - 1)/2$ and branches at rate $\sigma j$ when it has $j$ lines. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter page ranges agree with the published edition (Chapter 6, pp. 191–247).
- The graph is due to S. M. Krone and C. Neuhauser, *Ancestral processes with selection*, Theoret. Population Biol. 51 (1997), 210–237, <https://doi.org/10.1006/tpbi.1997.1299>, as both sources above cite it.
