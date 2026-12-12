# Ehrenfeucht-Harju-Petre-Prescott-Rozenberg theorem: the three molecular operations ld, hi and dlad assemble every micronuclear gene

In the intramolecular model of gene assembly in ciliates, every micronuclear gene pattern can be assembled by the three molecular operations ld, hi and dlad: every legal string reduces to the empty string.

Let pointers be the symbols $2,\dots,k$ and their barred copies $\bar 2,\dots,\bar k$, with $\bar{\bar p}=p$, and for a word $v=v_1\cdots v_m$ let $\bar v=\bar v_m\cdots\bar v_1$ be its reverse complement. A legal string is a word in which, for each pointer $p$, exactly two letters belong to $\{p,\bar p\}$; $p$ is positive if both are equal ($p\dots p$ or $\bar p\dots\bar p$) and negative if they differ. The string pointer reduction rules are: ld removes two adjacent equal occurrences, $u\,pp\,w\to uw$; hi applies to a negative pointer, $u\,p\,v\,\bar p\,w\to u\,\bar v\,w$ (and symmetrically with $\bar p\dots p$); dlad applies to positive pointers $p\ne q$ whose occurrences alternate, $u\,p\,v\,q\,w\,p\,x\,q\,y\to u\,w\,v\,x\,y$, with the barred versions treated as in the source.

**Theorem (Ehrenfeucht, Harju, Petre, Prescott and Rozenberg, 2003).** Under the hypotheses above, every nonempty legal string can be reduced to the empty string by a finite sequence of applications of ld, hi and dlad:

$$
\forall\,u\ \text{legal}:\quad u\ \xrightarrow{\ \{\mathrm{ld},\,\mathrm{hi},\,\mathrm{dlad}\}^{*}\ }\ \lambda .
$$

Each rule removes two or four letters and yields a legal string, so it suffices that some rule applies to every nonempty legal string: if a negative pointer exists hi applies, and otherwise all pointers are positive and either two occurrences are adjacent (ld) or two pointers alternate (dlad). The source proves this through an equivalent graph formulation on overlap graphs, in which hi and dlad become local complementation at a negative vertex and complementation between neighbourhoods of two adjacent vertices.

## Depends on

None.

## Proof depends on

- [Adjacency after local complementation](../../../../GraphTheory/planar-graphs-and-minors/rank-width-and-vertex-minors/local-complement-adj.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. MDS descriptors, pointers, reverse complement and legal strings.
2. Formal string pointer reduction rules ld, hi and dlad and preservation of legality.
3. Applicability lemma: some rule applies to every nonempty legal string; termination by length.
4. Equivalent graph pointer reduction on overlap graphs via local complementation.

## Sources

- [A. Ehrenfeucht, T. Harju, I. Petre, D. M. Prescott and G. Rozenberg, *Formal systems for gene assembly in ciliates*, Theoretical Computer Science 292(1) (2003), 199-219.](https://doi.org/10.1016/s0304-3975(01)00223-7)
- [A. Ehrenfeucht, T. Harju, I. Petre, D. M. Prescott and G. Rozenberg, Computation in Living Cells: Gene Assembly in Ciliates, Springer (2004).](https://doi.org/10.1007/978-3-662-06371-2)
