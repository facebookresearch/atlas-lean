# Root decomposition of typed plane trees

Let $\boldsymbol a$ be a sequence as in the simple variety of plane trees, with node types $N_{\boldsymbol a}$. For every $n\ge1$, the map sending an $\boldsymbol a$-typed plane tree of size $n$ to the pair made of its root label $(j,i)$ and the ordered list $(\tau_1,\ldots,\tau_j)$ of its root subtrees is a bijection onto the set of pairs $\big((j,i),(\tau_1,\ldots,\tau_j)\big)$ in which $(j,i)\in N_{\boldsymbol a}$, each $\tau_l$ is an $\boldsymbol a$-typed plane tree, and $1+|\tau_1|+\cdots+|\tau_j|=n$. The inverse attaches $\tau_1,\ldots,\tau_j$, in this order, below a new root labelled $(j,i)$. No tree has size $0$.

Let $\mathcal G$ denote the general plane trees: all unlabelled rooted plane trees, with size given by the number of vertices. Removing the root but retaining the order of its children gives a bijection from its trees of size $n\ge1$ onto the finite lists of general plane trees of total size $n-1$. In the language of constructions this is $\mathcal G\cong\mathcal Z\times\operatorname{SEQ}(\mathcal G)$, with $\mathcal Z$ a class with one object of size one.

## Depends on

- [Simple variety of plane trees](typed-plane-tree.md)
- [Rooted plane tree](../../../../../Biology/bioinformatics/rna-secondary-structure/rna-branching-polytope-and-parametric-folding/plane-tree.md)
- [Size of a rooted tree](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/size.md)
- [Combinatorial class](../ordinary-symbolic-method/combinatorial-class.md)
- [Sequence construction for unlabelled classes](../ordinary-symbolic-method/sequence-construction.md)
- [Cartesian product of combinatorial classes](../ordinary-symbolic-method/cartesian-product.md)

## Proof depends on

- [Induction principle for rooted trees](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/children-ind.md)
- [Children of a rooted tree](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/children.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.3, equation (28), p. 32](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.1, equation (66), p. 65, and the proof of Proposition I.5, p. 66](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VII.3, Figure VII.4, p. 453](https://ac.cs.princeton.edu/home/AC.pdf).
