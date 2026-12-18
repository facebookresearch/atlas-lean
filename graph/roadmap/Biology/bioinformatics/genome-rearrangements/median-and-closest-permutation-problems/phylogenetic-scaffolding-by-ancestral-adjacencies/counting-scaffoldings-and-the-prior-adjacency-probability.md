# Counting scaffoldings and the prior adjacency probability

Consider $n$ linear contigs, each with two distinct extremities. A scaffolding into
$p$ chromosomes joins extremities of different contigs, using each extremity at most
once, to form $p$ disjoint linear chromosomes with $n-p$ joins. Let $f(n,p)$ count
these scaffoldings. It is $0$ when $p>n$, and when $p=0$ with $n\ge1$.

**Lemma.** For $1\le p\le n$,

$$f(n, p) = \frac{n!}{p!}\,2^{\,n-p}\binom{n-1}{p-1}.$$

**Prior adjacency probability.** For two given extremities $v_1, v_2$ at the ends of two different contigs, not adjacent in the data, and $1 \le p < n$, exactly $f(n - 1, p)$ scaffoldings contain the adjacency $v_1 v_2$, so a uniformly random scaffolding joins them with probability

$$P(v_1 \sim v_2) = \frac{f(n-1, p)}{f(n, p)} = \frac{n - p}{2n(n-1)}.$$

For an adjacency between two genes $g_1, g_2$ at ends of two different contigs, and $1 \le p < n$, a single-gene contig can be joined at either of its two extremities, so the probability that some extremity of $g_1$ is joined to some extremity of $g_2$ is

$$P(g_1 \sim g_2) = \rho(g_1, g_2)\,\frac{n - p}{2n(n-1)},$$

where $\rho = 4$ if both contigs are single genes, $2$ if exactly one is, and $1$ otherwise. For $n = p$, $P(v_1 \sim v_2) = 0$ for all extremities $v_1, v_2$, and $P(g_1 \sim g_2)$ is $1$ for genes adjacent in the data and $0$ otherwise.

**Scaffolding by parsimony.** Let $1\le p<n$ and put $p(S)=(n-p)/(2n(n-1))$
for the genome $S$. For extremities $v_1,v_2$ of two different contigs, a base
$b>1$ and breakage cost $\mathrm{Br}>0$, the leaf costs are

$$c_1(v_1, v_2) = -\log_b P(v_1 \sim v_2), \qquad c_0(v_1, v_2) = -\log_b\big(1 - P(v_1 \sim v_2)\big).$$

Then $c_1 < c_0 + \mathrm{Br}$ if and only if $b > \big((1 - p(S))/p(S)\big)^{1/\mathrm{Br}}$.

## Remarks

The source's claims beyond the statement above.

- For two gene-tree nodes from the same species, the program minimizes the cost of gains and breakages over histories that explain the observed adjacencies. It minimizes separately over histories in which the pair is adjacent and in which it is not. ARt-DeCo changes DeCo's recurrence only at extant leaves and retains its $O(g^2 k^2)$ running time, where $g$ is the number of input gene trees and $k$ is their maximum size (Anselmetti et al., Methods, "A Dynamic programming scheme", opening paragraphs).
- Anselmetti et al. choose $b$ so that proposing the adjacency at an extant leaf costs less than losing it there. Under that rule the program proposes an extant adjacency whenever it reconstructs that adjacency in the closest ancestor (same section, paragraph before the bound on $b$).

## Expansion

The count follows by induction on $n$: removing one contig from a scaffolding into $p$ chromosomes either deletes a whole chromosome or splices out a contig from inside one, and summing the resulting terms with the hockey-stick identity $\sum_{i=r}^{n}\binom{i}{r} = \binom{n+1}{r+1}$ closes the recursion. Equivalently, a scaffolding is an ordered arrangement of the $n$ contigs into $p$ unordered nonempty lists ($\frac{n!}{p!}\binom{n-1}{p-1}$, Lah numbers) with an orientation for each of the $n - p$ joins ($2^{n-p}$). Merging two contigs into one reduces the count from $f(n, p)$ to $f(n - 1, p)$, which yields the ratio for two given extremities; the factor $\rho$ counts the extremity pairs available for a gene adjacency when a single-gene contig can be joined at either end. When genomes are completely assembled ($n = p$) the costs reduce to the infinite/zero rules of perfect-assembly parsimony; a Boltzmann weighting $e^{-s(h)/kT}$ of all adjacency histories gives supports for each proposed adjacency.

Proof prerequisites:

- [Unsigned Lah number](../../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/lah-numbers/unsigned-lah-number.md)

## Sources

- Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier, S. Bérard, "Ancestral gene synteny reconstruction improves extant species scaffolding", BMC Genomics 16 (Suppl 10) (2015) S11, Methods (partition of adjacencies, a priori adjacency probability, Lemma 1 and the dynamic programming scheme), <https://doi.org/10.1186/1471-2164-16-S10-S11>, PMCID PMC4603332.
