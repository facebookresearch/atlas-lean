# Dell–van Melkebeek kernel lower bounds via sparsification

Dell and van Melkebeek proved that, unless coNP is in NP/poly, satisfiability of $n$-variable $d$-CNF formulas cannot be compressed to $O(n^{d-\varepsilon})$ bits, and vertex cover parameterized by the cover size $k$ has no kernel or compression of $O(k^{2-\varepsilon})$ bits.

**Theorem (Dell and van Melkebeek, 2014).** Call a map $f$ from strings to strings a *compression of size $s(\cdot)$* of a problem $\Pi$ if $f$ is computable in polynomial time and there is a language $L'$ (arbitrary, not necessarily in NP) such that for every instance $x$ of $\Pi$, $x \in \Pi \iff f(x) \in L'$, and $|f(x)| \le s(x)$ bits. Let $\mathsf{NP}/\mathrm{poly}$ be the class of languages decided by nondeterministic polynomial-time machines with advice strings of polynomial length depending only on the input length.

(1) Let $d \ge 3$ be an integer and $\varepsilon > 0$. If satisfiability of $d$-CNF formulas has a compression of size $O(n^{d-\varepsilon})$, where $n$ is the number of variables, then $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$, and hence the polynomial-time hierarchy collapses to its third level.

(2) Let $d \ge 2$ be an integer and $\varepsilon > 0$. If vertex cover on $d$-uniform hypergraphs with $n$ vertices has a compression of size $O(n^{d-\varepsilon})$, then $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$.

(3) In particular, unless $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$, for every $\varepsilon > 0$, Vertex Cover parameterized by the solution size $k$ (given a graph and $k$, is there a vertex cover with at most $k$ vertices?) has no compression, and in particular no kernel, whose output has $O(k^{2-\varepsilon})$ bits.

The source proves (1) and (2) in the stronger setting of two-party communication protocols in which a polynomial-time (even co-nondeterministic) first player sends $O(n^{d-\varepsilon})$ bits to a computationally unbounded second player.

## Expansion

The core is a *complementary witness lemma* in the style of Fortnow and Santhanam: if the OR of $t$ instances of an NP-complete problem, each of size $s$, has a cheap protocol, then the complement has short nondeterministic proofs with advice. Dell and van Melkebeek sharpen this to the *packing* regime: they construct, using dense sets of integers without three-term arithmetic progressions, a polynomial-time reduction that embeds the OR of $t = n^{d-o(1)}$ instances of $d$-SAT (or of clique-like problems) into a single instance on only $n$ variables, the $t$ instances being placed on cliques of a packing of $d$-sets; a protocol of cost $O(n^{d-\varepsilon}) = o(t)$ for the combined instance then yields an OR-protocol of cost $o(t)$, which the complementary witness lemma converts into $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$. Item (3) follows from (2) with $d = 2$ because $k \le n$, and Yap's theorem gives the collapse of the hierarchy.

A formalization needs the definitions of compression and $\mathsf{NP}/\mathrm{poly}$, the complementary witness lemma, Behrend-type constructions of progression-free sets used for the packing, the OR-embedding reduction, and Yap's theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Complementary witness lemma: an OR-compression (or low-cost OR-protocol) for an NP-complete language implies $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$.
- Existence of subsets of $\{1, \dots, N\}$ of size $N^{1-o(1)}$ without three-term arithmetic progressions (Behrend), used to pack $d$-cliques.
- Packing lemma: $n^{d-o(1)}$ edge-disjoint copies of $K_{n'}^{(d)}$-type structures on a common $n$-vertex set, giving the OR-embedding of many instances into one.
- Yap's theorem: $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$ implies that the polynomial-time hierarchy collapses to its third level.

## Depends on

- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [OR-SAT is not compressible unless NP ⊆ coNP/poly](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/or-sat-is-not-compressible-unless-np-in-conp-poly.md)
- [Instance compression of parametric problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/instance-compression-of-parametric-problems.md)

## Sources

- H. Dell and D. van Melkebeek, "Satisfiability allows no nontrivial sparsification unless the polynomial-time hierarchy collapses", Journal of the ACM 61(4) (2014), Article 23, 1–27, [https://doi.org/10.1145/2629620](https://doi.org/10.1145/2629620) (main results, as stated in the abstract: no protocol of cost $O(n^{d-\varepsilon})$ for $d$-CNF satisfiability, $d \ge 3$, and for vertex cover on $d$-uniform hypergraphs, $d \ge 2$, unless $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$; consequences for kernelization).
