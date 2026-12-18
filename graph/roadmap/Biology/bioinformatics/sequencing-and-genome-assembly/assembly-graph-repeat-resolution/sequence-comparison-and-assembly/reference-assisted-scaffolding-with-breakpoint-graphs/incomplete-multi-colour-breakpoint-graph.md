# Incomplete multi-colour breakpoint graph

Let the synteny blocks be the elements of a set $\mathcal{B}$. Each block $b$ has two extremities, its head $b^h$ and its tail $b^t$. A signed block is $+b$ ($b$ read forwards) or $-b$ ($b$ read backwards); a forward block is read from its tail to its head (this reading direction is a convention; the source does not fix one), so the left end of $+b$ is $\ell(+b) = b^t$ and its right end $r(+b) = b^h$, while $\ell(-b) = b^h$ and $r(-b) = b^t$. A chromosome is a linear or a circular sequence $x_1, \dots, x_n$ of signed blocks; its adjacencies are the unordered pairs $\{r(x_i), \ell(x_{i+1})\}$ for $1 \le i < n$, together with $\{r(x_n), \ell(x_1)\}$ when the chromosome is circular and $n \ge 1$. A genome is a list of chromosomes, the contigs for the target assembly, and its adjacencies are those of its chromosomes.

For an assembly $A$ and reference genomes $P_1, \dots, P_k$, the incomplete multi-colour breakpoint graph $BG(A, P_1, \dots, P_k)$ has vertex set

$$V = \{\, b^{h}, b^{t} : b \in \mathcal{B} \,\},$$

and is given colour by colour: for each colour $c \in \{\mathrm{red}, P_1, \dots, P_k\}$, two distinct extremities are joined by an edge of colour $c$ whenever they form an adjacency of the genome of colour $c$, which is $A$ for red. Two extremities may thus be joined by edges of several colours, one for each genome in which they are adjacent.

## Remarks

Its properties for filtered blocks, every block occurring exactly once in $A$ and at most once in each $P_c$, are stated on their own pages: [at most one edge of each colour](../../../reference-assisted-scaffolding/incomplete-breakpoint-graph-neighbor-set.md); the red edges of a complete genome form a [matching covering all extremities but the ends of its linear chromosomes](../../../reference-assisted-scaffolding/is-matching-of-contains-each-once.md), and a [perfect matching when every chromosome is circular](../../../reference-assisted-scaffolding/is-perfect-matching-top.md); the [vertices without a red edge](../../../reference-assisted-scaffolding/forall-not-adj-red-iff.md) are the ends of the contigs; and the [perfect completions of the red matching](../../../reference-assisted-scaffolding/is-perfect-matching-top-iff.md) are the perfect matchings of these ends. With two colours, the union of its edges is the [classical breakpoint graph](../../../reference-assisted-scaffolding/sup-adj-graph-eq-breakpoint-graph.md) of the two genomes.

## Sources

- M. Kolmogorov, B. Raney, B. Paten, S. Pham, "Ragout—a reference-assisted assembly tool for bacterial genomes", Bioinformatics 30(12) (2014) i302–i309, section 2.2.1 ("Incomplete multi-color breakpoint graphs"), <https://doi.org/10.1093/bioinformatics/btu280> (PMC4058940).
