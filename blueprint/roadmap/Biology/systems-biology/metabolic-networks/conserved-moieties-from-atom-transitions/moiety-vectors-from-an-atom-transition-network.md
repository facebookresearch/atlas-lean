# Moiety vectors from an atom transition network

Each connected component of an atom transition network traces one atom through a metabolic network. Its atom conservation vector counts its atoms in each metabolite; the components with a common atom conservation vector form one conserved moiety, whose moiety vector is that common vector.

**Setting.** Let a metabolic network have metabolites $1,\dots,m$ and internal reactions. Each internal reaction carries an atom mapping that sends each atom of a substrate to a single atom of the same element in a product; one such pair is an atom transition. The **atom transition network** is the directed graph whose vertices are the atoms of the metabolites, each belonging to exactly one metabolite, and whose edges are the atom transitions of the internal reactions, directed from substrate atom to product atom. A **component** is a maximal subgraph that is connected when edge directions are ignored.

**Definition.**

1. The **atom conservation vector** of a component $C$ is $a_C\in\mathbb N_0^m$, whose entry $a_{C,i}$ is the number of atoms of $C$ that belong to metabolite $i$.
2. Two components $C$ and $C'$ are **isomorphic** if $a_C=a_{C'}$. A **conserved moiety** is an isomorphism class $\mathcal K$ of components, and its **moiety vector** is $l_{\mathcal K}=a_C$ for any $C\in\mathcal K$.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Context.* The source introduces these moiety vectors as a refinement of the moiety vectors of Schuster and Hilgetag, which are nonnegative integer vectors in the left null space of the internal stoichiometric matrix (its Eqs. (2)–(3)), so that a moiety vector also corresponds to an identifiable group of atoms. It also merges the components of a class into a single moiety graph. Neither the relation to the left null space nor the moiety graph is part of this page.

## Sources

- H. S. Haraldsdóttir and R. M. T. Fleming, *Identification of conserved moieties in metabolic networks by graph theoretical analysis of atom transition networks*, PLOS Computational Biology 12 (2016) e1004999, <https://doi.org/10.1371/journal.pcbi.1004999>, published open-access version (PubMed Central PMC5117560): Theoretical Framework, "Atom transition networks" (atom transitions, directed graph) and "Moiety vectors" (Eqs. (2)–(3)); Results, "Identification of conserved moieties in the dopamine synthesis pathway" (connected components); Methods, "Identification of conserved moieties" (Eq. (12), isomorphic components, moiety vector $l_k=a_h$ for $h\in K$).
