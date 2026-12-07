# Algebraic dynamic programming problem

This page defines an algebraic dynamic programming (ADP) problem: what specifies it, what an instance of it and its search space are, and what it means to solve an instance. The running example is RNA secondary structure folding.

**Setting and notation.** The input alphabet $\mathcal{A}$ is a finite set of characters. $\mathcal{A}^*$ is the set of strings over $\mathcal{A}$ of any length, and $|w|$ is the length of a string $w$. For RNA, $\mathcal{A} = \{a, c, g, u\}$.

A signature $\Sigma$ is a set of function symbols, each with an arity, that label the nodes of candidate trees. Its leaves are characters of $\mathcal{A}$ or subwords of the input. The yield of a tree is the string of its leaves, read from left to right.

A tree grammar $\mathcal{G}$ over $\Sigma$ has nonterminals, an axiom and productions whose right-hand sides are trees over $\Sigma$. It describes the set of trees over $\Sigma$ that can be derived from the axiom by its rules.

For a candidate tree $t$, $\varepsilon(t)$ is the value of $t$ under the algebra $\varepsilon$. It is obtained by replacing each function symbol of $t$ by its interpretation in $\varepsilon$. The notation $[\, \varepsilon(t) \mid t \in \mathcal{G}(w) \,]$ is the list of the values $\varepsilon(t)$ of all trees $t$ in $\mathcal{G}(w)$.

**Definition.** An ADP problem is specified by a signature $\Sigma$ over an input alphabet $\mathcal{A}$, a tree grammar $\mathcal{G}$ over $\Sigma$, and a $\Sigma$-evaluation algebra $\varepsilon$, which interprets each function symbol of $\Sigma$ as a function on a value set and carries an objective function $h$ mapping lists of values to lists of values. An instance is a string $w \in \mathcal{A}^*$; its search space $\mathcal{G}(w)$ is the set of trees of $\mathcal{G}$ whose yield is $w$ (for RNA folding, the candidate secondary structures of $w$). Solving the instance means computing

$$h\big[\, \varepsilon(t) \mid t \in \mathcal{G}(w) \,\big]$$

in time and space polynomial in $|w|$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The definition separates the search space (the grammar) from scoring (the algebra) and from the choice (the objective), so that one grammar can be reused with many algebras.

## Sources

- P. Steffen, R. Giegerich, "Versatile and declarative dynamic programming using pair algebras", BMC Bioinformatics 6 (2005) 224, Definition 1, <https://doi.org/10.1186/1471-2105-6-224> (PMC1261154).
