# Running time of the simple work-list algorithm

Let $L$ be a complete lattice of finite height $h \ge 1$, the largest number of strict steps $a_0 \sqsubset a_1 \sqsubset \cdots \sqsubset a_h$ in a chain of $L$. Let constraint functions $f_1, \dots, f_n : L^n \to L$ of the $n \ge 1$ nodes $v_1, \dots, v_n$ of a control-flow graph have a monotone combined function, and let dependency sets $\mathrm{dep}(v_i)$ contain every $v_j$ for which $f_j$ depends on $x_i$, as for the [simple work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md). Write $\mathrm{dep}^{-1}(v) = \{w \mid v \in \mathrm{dep}(w)\}$, and suppose that $|\mathrm{dep}(v)|$ and $|\mathrm{dep}^{-1}(v)|$ are at most a constant $c$ for every node $v$. Suppose that setting $x_i = \bot$, testing whether the work-list is empty, adding a node to it and removing one each take time at most $1$, that retrieving $\mathrm{dep}(v_i)$ and enumerating its members take time at most $1 + |\mathrm{dep}(v_i)|$ together, and that computing $y = f_i(x_1, \dots, x_n)$, comparing $y$ with $x_i$ and assigning $x_i = y$ take time at most $k \ge 1$ together, for every $i$ and every $(x_1, \dots, x_n) \in L^n$.

**Theorem.** The simple work-list algorithm runs in time $O(n \cdot h \cdot k)$, whatever node each iteration removes, with a constant that depends only on $c$. The time to construct the dependency sets is not counted.

## Expansion

Statement prerequisites:

- [One iteration of the simple work-list algorithm](step.md)
- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/spa.pdf>, archived at <https://web.archive.org/web/20261015192618/https://cs.au.dk/~amoeller/spa/spa.pdf>, Section 5.3, pp. 60–61 (the map $\mathrm{dep}$, its inverse $\mathrm{dep}^{-1}$ and the procedure SimpleWorkListAlgorithm on p. 60; the bound $O(n \cdot h \cdot k)$ and Exercise 5.20 on p. 61)
