# Moiety vectors from an atom transition network

Each connected component of an atom transition network traces one atom through a metabolic network; counting its atoms in each metabolite gives a nonnegative integer vector, components with the same counts are merged into one conserved moiety, and that count vector is the moiety's vector.

**Setting.** Let a closed metabolic network have metabolites $1,\dots,m$, internal reactions $1,\dots,u$ and internal stoichiometric matrix $N\in\mathbb Z^{m\times u}$. Use the [atom mappings and atom graph](../../../../bioinformatics/atom-level-branching-metabolic-pathways/minimal-complete-atom-transfer-pathway-is-np-hard.md) of its internal reactions: vertices are metabolite atom positions and directed edges are substrate-to-product atom mappings. Each vertex belongs to exactly one metabolite. The source calls this graph the **atom transition network**.

**Definition.**

1. For a connected component $C$ of the underlying undirected graph, its **atom conservation vector** $a_C\in\mathbb N_0^m$ has entry $a_{C,i}$ equal to the number of atoms of $C$ that belong to metabolite $i$.
2. Two components $C$ and $C'$ are **isomorphic** if $a_C=a_{C'}$. A **moiety graph** is obtained by merging one isomorphism class of components into a single graph whose nodes are instances of a conserved moiety, and the **moiety vector** of that moiety graph is the common atom conservation vector of the class.

A **conservation vector** lies in the [left kernel of the stoichiometric matrix](../../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/conserved-moiety-metabolic-control/conserved-pool-reduced-coordinates.md): $N^{\mathsf T}z=0$. Moiety vectors are nonnegative integer vectors by construction; whether they are conservation vectors depends on the atom mappings (see Expansion).

## Depends on

- [Atom mappings and atom graph](../../../../bioinformatics/atom-level-branching-metabolic-pathways/minimal-complete-atom-transfer-pathway-is-np-hard.md)
- [Reduced coordinates for conserved pools](../../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/conserved-moiety-metabolic-control/conserved-pool-reduced-coordinates.md)

## Proof depends on

None.

## Expansion

*Algorithm and cost.* Connected components can be found by Tarjan's algorithm in $O(p+q)$ time for $p$ atoms and $q$ atom transitions; isomorphism of components reduces to comparing their atom conservation vectors, at most $\tfrac14(p^2/2-p)$ pairwise comparisons since there are at most $p/2$ components, so the source reports an overall worst-case cost of $O(p^2+q)$.

*What the vectors span.* Moiety vectors need not span the left null space of $N$: the source finds spanning sets for a small dopamine-synthesis network but not for two larger networks, where the computed moiety vectors span a proper subspace. Different atom mappings can give different moieties, and variable mappings between recurring metabolite pairs can produce composite moiety vectors, which the source decomposes by a separate mixed-integer program.

*Conservation.* The source builds its atom mappings so that hydrogen and charge balance in each reaction match the stoichiometric matrix, and states that this is essential for the computed moiety vectors to lie in the left null space of $N$; it reports that its computed vectors do. The page does not state a general theorem giving conditions on atom mappings under which every moiety vector is a conservation vector.

*Earlier definition.* Schuster and Hilgetag defined a moiety vector as a nonnegative integer vector in the left null space and a maximal one as one that is not a positive integer combination of two others; the source's definition adds that the vector counts one identifiable group of atoms, which the construction above makes exact. Finding nonnegative integer conservation vectors without atom data, by nonnegative integer factorization, is the approach the source contrasts with, which it notes is computationally hard in general.

## Sources

- H. S. Haraldsdóttir and R. M. T. Fleming, *Identification of conserved moieties in metabolic networks by graph theoretical analysis of atom transition networks*, PLOS Computational Biology 12 (2016) e1004999, <https://doi.org/10.1371/journal.pcbi.1004999>, read in the published open-access version (PubMed Central PMC5117560): Theoretical Framework, "Moiety vectors" (Eqs. (2)–(4) and the refined definition) and "Atom transition networks"; Results, "Moiety graphs for all seven conserved moieties in DAS" (moiety vector from a moiety graph) and "Computational complexity" (Eq. (10)); Methods, "Identification of conserved moieties" (Eqs. (12)–(13)), "Generation of atom transition networks" (balancing of atom mappings with the stoichiometric matrix) and "Decomposition of moiety vectors".
