# Perez-Arenas-Gutierrez: semantics and complexity of SPARQL

Under the compositional semantics of SPARQL graph patterns, evaluation is PSPACE-complete in combined complexity because of OPTIONAL, NP-complete for patterns with AND, FILTER and UNION, and coNP-complete for well-designed patterns with AND, FILTER and OPTIONAL.

**Theorem (Pérez, Arenas and Gutierrez, 2009).** SPARQL graph patterns are built from triple patterns by AND, UNION, OPT (OPTIONAL) and FILTER $R$, where $R$ is a Boolean combination of atoms $\mathrm{bound}(?x)$, $?x = c$ and $?x = ?y$. They are evaluated over an RDF graph $G$ into finite *sets* of partial mappings $\llbracket P \rrbracket_G$ by the compositional set semantics of the paper (join of compatible mappings for AND, union for UNION, left outer join for OPT, and selection for FILTER, where an atom $?x = c$ or $?x = ?y$ is false under a mapping that leaves one of its variables unbound). The *evaluation problem* asks, given a pattern $P$, a graph $G$ and a mapping $\mu$, whether $\mu \in \llbracket P \rrbracket_G$; complexity is combined complexity in $\lvert P \rvert + \lvert G \rvert$.

1. For patterns using only AND and FILTER, evaluation is decidable in time $O(\lvert P \rvert \cdot \lvert G \rvert)$.
2. For patterns using AND, FILTER and UNION, evaluation is $\mathsf{NP}$-complete.
3. For arbitrary patterns, evaluation is $\mathsf{PSPACE}$-complete.
4. Call a UNION-free pattern *well-designed* if (a) for every subpattern $(P'\ \mathrm{FILTER}\ R)$ every variable of $R$ occurs in $P'$, and (b) for every subpattern $P'' = (P_1\ \mathrm{OPT}\ P_2)$, every variable of $P_2$ that occurs outside $P''$ also occurs in $P_1$. For well-designed patterns using AND, FILTER and OPT, evaluation is $\mathsf{coNP}$-complete.

## Expansion

Item 1 evaluates the pattern against the single mapping $\mu$: each triple pattern is instantiated by $\mu$ and looked up in $G$. Item 2 guesses, for each UNION, the branch that produces $\mu$, reducing to item 1, and hardness reduces from 3-SAT. For item 3, membership is a recursive procedure on the syntax tree whose space is polynomial, and hardness reduces quantified Boolean formulas, with nested OPT simulating negation and alternation. For item 4, well-designedness lets one rewrite the pattern into OPT normal form, a tree of AND-blocks of triple patterns and filters connected by OPT, and $\mu \in \llbracket P \rrbracket_G$ holds iff there is a subtree $T$ of this tree containing the root such that $\mathrm{dom}(\mu)$ is the set of variables of $T$, $\mu$ maps every triple pattern of $T$ into $G$ and satisfies every filter of $T$, and for no child block $B$ of $T$ outside $T$ is there an extension of $\mu$ satisfying $B$; the subtree is determined by $\mathrm{dom}(\mu)$, so the first part is polynomial and the last part is a universal condition over extensions, which gives $\mathsf{coNP}$, while hardness reduces from the complement of 3-SAT using a single OPT whose optional part encodes a satisfying assignment.

Key unstated prerequisites needed before this node is ready for formalization:

- The compositional set semantics of SPARQL patterns: compatibility, join, union, left outer join and filters with unbound variables.
- OPT normal form of well-designed patterns and the subtree characterization of their answers.
- The quantified Boolean formula reduction using nested OPT.

## Depends on

- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- J. Pérez, M. Arenas and C. Gutierrez, "Semantics and complexity of SPARQL", ACM Transactions on Database Systems 34(3) (2009), Article 16, [doi:10.1145/1567274.1567278](https://doi.org/10.1145/1567274.1567278) (the complexity theorems for evaluation of SPARQL fragments and of well-designed patterns).
