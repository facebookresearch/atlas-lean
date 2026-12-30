# Nearest-neighbor doublet counts

Let $B=\{A,T,C,G\}$, with the complement exchanging $A$ with $T$ and $C$
with $G$. A doublet class is an orbit of ordered pairs in $B^2$ under the
[length-two reverse complement](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/rc-2.md),
$(a,b)\mapsto(\bar b,\bar a)$. In a label such as $CA/GT$, the letters before
the slash are the representative pair on the top strand; the letters after
it are their complements in the same positions on the antiparallel strand.
Use the class order

$$AA/TT,\ AT/TA,\ TA/AT,\ CA/GT,\ GT/CA,\ CT/GA,\ GA/CT,\ CG/GC,\ GC/CG,\ GG/CC.$$

Let $w=(w_0,\ldots,w_{n-1})$ be a word in $B$ of length $n\ge 2$. The set
$I$ of starting positions for adjacent pairs is $\{0,\ldots,n-2\}$ for a
linear word and $\{0,\ldots,n-1\}$ for a cyclic word. For $a,b\in B$, put

$$N_{ab}(w;I)=\#\{i\in I:(w_i,w_{(i+1)\bmod n})=(a,b)\}.$$

The doublet-count map $D$ assigns to $(w,I)$ the vector in $\mathbb N^{10}$
whose component for class $j$ is $D_j(w;I)=\sum_{(a,b)\in j}N_{ab}(w;I)$.
A pair equal to its reverse complement belongs to a singleton class and
is counted once per occurrence. These are stacking counts, not initiation
or symmetry contributions.

## Depends on

- [Reverse complement of a word](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/rc-2.md)

## Proof depends on

None.

## Sources

- [J. SantaLucia Jr., *A unified view of polymer, dumbbell, and oligonucleotide DNA nearest-neighbor thermodynamics* (Methods, The Rank of the Stacking Matrix; ref. 10 as cited there)][santalucia1998unified], *Proceedings of the National Academy of Sciences USA* 95(4) (1998), 1460–1465, [DOI](https://doi.org/10.1073/pnas.95.4.1460). The [open-access copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC19045/) is recorded as read at that subsection: column rank and invariants, eight for polymers due to the composition constraints, nine for dumbbells, full parameter sets for oligonucleotides, nonunique least-squares parameters and the SVD solution, and uniqueness of $AA/TT$ and $GG/CC$. The eight independent sequences credited to Vologodskii and coauthors are displayed as an image.
- [P. Licinio and J. C. O. Guerra, *Irreducible representation for nucleotide sequence physical properties and self-consistency of nearest-neighbor dimer sets* (Eq. 6; Double strands, Eq. 9 and surrounding discussion)][licinio2007irreducible], *Biophysical Journal* 92(6) (2007), 2000–2006, [DOI](https://doi.org/10.1529/biophysj.106.095059). The [open-access copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC1861801/) is recorded as read, including the equation images: four single-strand closure relations for circular sequences, of which any three are independent, and two independent double-strand closure relations on ten conjugate doublet counts, leaving eight independent combinations.
