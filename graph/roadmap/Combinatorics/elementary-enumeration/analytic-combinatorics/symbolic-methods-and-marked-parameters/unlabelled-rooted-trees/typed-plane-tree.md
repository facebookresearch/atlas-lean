# Simple variety of plane trees

Let $\boldsymbol a=(a_j)_{j\ge0}$ be a sequence of nonnegative integers with $a_0\ge1$. Its set of node types is $N_{\boldsymbol a}=\{(j,i):j\ge0,\ 1\le i\le a_j\}$, and the type $(j,i)$ has arity $j$. An $\boldsymbol a$-typed plane tree is a rooted ordered tree with vertex labels in $N_{\boldsymbol a}$ in which every vertex labelled $(j,i)$ has exactly $j$ children, that is, the subtree rooted at that vertex has exactly $j$ root subtrees. Its size is its number of vertices. The characteristic series of $\boldsymbol a$ is

$$\phi_{\boldsymbol a}(u)=\sum_{j\ge0}a_j\,u^j\in\mathbb Z[[u]].$$

The class $\mathcal T_{\boldsymbol a}$ of all $\boldsymbol a$-typed plane trees with this size map is called the unlabelled plane simple variety of trees with characteristic series $\phi_{\boldsymbol a}$.

For $0\in\Omega\subseteq\mathbb Z_{\ge0}$, an $\Omega$-restricted plane tree is an unlabelled rooted plane tree in which the number of children of each vertex belongs to $\Omega$.

## Depends on

- [Rooted ordered tree](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)
- [Size of a rooted tree](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/size.md)
- [Rooted plane tree](../../../../../Biology/bioinformatics/rna-secondary-structure/rna-branching-polytope-and-parametric-folding/plane-tree.md)
- [Combinatorial class](../ordinary-symbolic-method/combinatorial-class.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.1, restricted plane trees, their characteristic series, and node types of equal outdegree (multisets of degrees), pp. 65–66](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VII.3, Figure VII.4, unlabelled plane case, p. 453](https://ac.cs.princeton.edu/home/AC.pdf).
