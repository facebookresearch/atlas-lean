# NP-hardness of guided genome halving

The decision version of guided genome halving with one outgroup, under the breakpoint distance and with a score bound, is NP-hard.

A [genome](genome.md) is a list of linear chromosomes, each a list of signed symbols, a symbol together with an orientation. A [doubled genome](doubled-genome.md) is a genome whose symbols also carry a Boolean copy label. A genome is [well formed](well-formed-2.md) on $1, \dots, n$ with $\chi$ chromosomes when it has $\chi$ nonempty chromosomes and each symbol $1, \dots, n$ occurs exactly once, in one of its two orientations. A doubled genome is [well formed](well-formed-doubled.md) on $1, \dots, n$ with $2\chi$ chromosomes when it has $2\chi$ nonempty chromosomes and each labelled copy $(i, \mathrm{false})$ and $(i, \mathrm{true})$ of each $i \in \{1, \dots, n\}$ occurs exactly once, in one of its two orientations, with no other symbol. The [breakpoint distance](breakpoint-distance.md) $d_B(g, h)$ is the number of adjacencies of $g$ absent from $h$, where the adjacencies of a chromosome are its internal links, unordered pairs of neighbouring extremities, together with its two telomeres.

For a genome $a$ and a labelling $\ell$ of its symbols by copy labels, the [doubled ancestor](doubled-ancestor.md) is the doubled genome $A' \oplus A''$, where $A'$ is $a$ with each symbol $i$ [labelled](label-copies.md) $\ell(i)$ and $A''$ is $a$ with each symbol labelled $\lnot\ell(i)$. For a doubled genome $t$ and an outgroup genome $r$, the [guided score](guided-score.md) of $(a, \ell)$ is

$$
d_B(A' \oplus A'', t) + d_B(a, r).
$$

An [instance](instance-data.md) is a doubled genome $t$, a genome $r$ and a bound $k$. The [decision problem of guided genome halving](guided-genome-halving-dec.md) [decodes](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode.md) its bit-string input as an instance. It answers yes exactly when the bit string decodes to some $(t, r, k)$ such that, with $n$ the number of symbol occurrences in $r$ and $\chi$ the number of its chromosomes:

- $r$ is well formed on $1, \dots, n$ with $\chi$ chromosomes;
- $t$ is a well-formed doubled genome on $1, \dots, n$ with $2\chi$ chromosomes;
- some genome $a$, well formed on $1, \dots, n$ with $\chi$ chromosomes, and some labelling $\ell$ have guided score at most $k$.

Undecodable bit strings and malformed instances are no-instances.

**Theorem.** The decision problem of guided genome halving is [NP-hard](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md): every problem in NP reduces to it by a polynomial-time many-one reduction.

## Remarks

The source's claims beyond the statement above.

- Of the proof: "We prove that GGH for one outgroup under the breakpoint distance $d_B$ is NP-hard, using a reduction from the Breakpoint Median Problem. The latter is NP-hard, both for unichromosomal (Bryant, 1998) and multichromosomal genomes (E.Tannier, personal communication)." (Zheng et al., Section 5). The reduction sets "$T = P_1 \oplus Q_2$", the [median terminal](median-terminal.md) of $P$ and $Q$, and its Theorem 1 reads: "Genome A, the solution of GGH for T and C [sic], is also the solution of the Breakpoint Median Problem on genomes P, Q and R" (Section 5).

## Sources

- C. Zheng, Q. Zhu, Z. Adam, D. Sankoff, "Guided genome halving: hardness, heuristics and the history of the Hemiascomycetes", *Bioinformatics* 24 (2008), i96–i104, Section 2 (genomes, breakpoint distance, genome halving, problem statement) and Section 5 (reduction from the breakpoint median problem, Lemmas 1–2 and Theorem 1), <https://doi.org/10.1093/bioinformatics/btn146> (PMC2718624).
