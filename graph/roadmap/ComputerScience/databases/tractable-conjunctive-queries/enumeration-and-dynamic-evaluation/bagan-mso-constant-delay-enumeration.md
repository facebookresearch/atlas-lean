# Bagan: MSO queries on bounded-treewidth structures in constant delay

On classes of structures of bounded treewidth, the answers to a monadic second-order query with free first-order variables can be enumerated with linear-time preprocessing and constant delay, using deterministic tree automata running over tree decompositions.

**Theorem (Bagan, 2006).** Work in the RAM model with uniform cost and registers of $O(\log n)$ bits for inputs of size $n$. A query $\varphi(\bar x)$ is *enumerable with preprocessing $p(n)$ and constant delay* on a class $\mathcal{C}$ if there is an algorithm that, given $\mathfrak{A} \in \mathcal{C}$ of size $n$, first runs a preprocessing phase of time $O(p(n))$ and then outputs the tuples of $\varphi(\mathfrak{A})$ one by one without repetition, followed by an end-of-enumeration signal, such that the time from the end of preprocessing to the first output (or to the end signal when $\varphi(\mathfrak{A})$ is empty), the time between consecutive outputs, and the time from the last output to the end signal are each bounded by a constant depending only on $\varphi$ and $\mathcal{C}$ (and on the further parameters named). Fix $k \ge 1$ and a finite relational signature, and let $\mathcal{C}_k$ be the class of finite relational structures of treewidth at most $k$ over it. For every MSO formula $\varphi(\bar x)$ whose free variables are first-order, $\varphi$ is enumerable on $\mathcal{C}_k$ with linear preprocessing and constant delay. More generally, for MSO formulas with free first-order and set variables, the answers can be enumerated after linear preprocessing with delay linear in the size of each next answer.

## Expansion

A tree decomposition of width $k$ is computed in linear time (Bodlaender) and the structure is encoded as a labelled tree; by the Thatcher–Wright and Courcelle correspondence, $\varphi$ is recognized by a deterministic bottom-up tree automaton reading the tree annotated with the positions of the free variables. The preprocessing computes, by dynamic programming, for every node and state the information needed to know which partial assignments can be completed, and the enumeration walks the tree, branching only where an extension is guaranteed to succeed, which bounds the delay by the size of the output tuple.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree decompositions of bounded width and their linear-time computation.
- Translation of MSO formulas over encoded tree decompositions into deterministic tree automata.
- Dynamic programming for completability of partial assignments and the enumeration procedure.

## Depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Proof depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)
- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Courcelle's theorem: linear-time $\mathrm{MSO}_2$ model checking on bounded treewidth](../../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/courcelle-theorem-mso2-linear-time.md)

## Sources

- G. Bagan, "MSO queries on tree decomposable structures are computable with linear delay", Computer Science Logic (CSL 2006), Lecture Notes in Computer Science 4207, Springer, 2006, pp. 167–181, [doi:10.1007/11874683_11](https://doi.org/10.1007/11874683_11) (main theorem on linear-delay (constant delay for first-order free variables) enumeration of MSO queries on bounded-treewidth structures).
