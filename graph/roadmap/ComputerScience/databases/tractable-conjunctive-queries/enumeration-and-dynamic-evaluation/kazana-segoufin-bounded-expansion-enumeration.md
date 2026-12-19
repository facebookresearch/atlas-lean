# Kazana-Segoufin: first-order enumeration on classes of bounded expansion

On every class of structures with bounded expansion, which includes bounded degree, bounded treewidth and excluded-minor classes, the answers to first-order queries can be enumerated with linear preprocessing and constant delay, and counted in linear time.

**Theorem (Kazana and Segoufin, 2013).** Work in the RAM model with uniform cost and registers of $O(\log n)$ bits for inputs of size $n$. A query $\varphi(\bar x)$ is *enumerable with preprocessing $p(n)$ and constant delay* on a class $\mathcal{C}$ if there is an algorithm that, given $\mathfrak{A} \in \mathcal{C}$ of size $n$, first runs a preprocessing phase of time $O(p(n))$ and then outputs the tuples of $\varphi(\mathfrak{A})$ one by one without repetition, followed by an end-of-enumeration signal, such that the time from the end of preprocessing to the first output (or to the end signal when $\varphi(\mathfrak{A})$ is empty), the time between consecutive outputs, and the time from the last output to the end signal are each bounded by a constant depending only on $\varphi$ and $\mathcal{C}$ (and on the further parameters named). Let $\mathcal{C}$ be a class of finite relational structures over a fixed signature with bounded expansion (the Gaifman graphs of the structures form a class of bounded expansion in the sense of Nešetřil and Ossona de Mendez); classes of bounded degree are a special case, though the constants obtained for them by the bounded-degree results may differ. For every first-order formula $\varphi(\bar x)$:

1. $\varphi$ is enumerable on $\mathcal{C}$ with linear preprocessing and constant delay;
2. given $\mathfrak{A} \in \mathcal{C}$, the number $\lvert \varphi(\mathfrak{A}) \rvert$ can be computed in time linear in $\lvert \mathfrak{A} \rvert$, counting arithmetic operations on numbers of $O(\lvert \bar x \rvert \log n)$ bits as constant time;
3. first-order sentences can be evaluated on $\mathcal{C}$ in linear time (a new proof of a known result).

## Expansion

Classes of bounded expansion admit low tree-depth colorings: for every $p$ there is a coloring with boundedly many colors, computable in linear time, such that any $p$ color classes induce a substructure of bounded tree-depth. The proof uses such colorings and a quantifier elimination procedure: after expanding the structure with linearly many new unary and functional symbols, every first-order formula becomes equivalent to a quantifier-free formula, and quantifier-free queries over functional structures of this kind are enumerated with constant delay and counted in linear time.

Key unstated prerequisites needed before this node is ready for formalization:

- Classes of bounded expansion and low tree-depth colorings computable in linear time.
- The quantifier elimination procedure for first-order logic over colored functional expansions.
- Constant-delay enumeration and linear counting for quantifier-free queries over functional structures.

## Depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Proof depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)
- [Durand-Grandjean: first-order queries on bounded-degree structures in constant delay](durand-grandjean-fo-bounded-degree-enumeration.md)

## Sources

- W. Kazana and L. Segoufin, "Enumeration of first-order queries on classes of structures with bounded expansion", Proceedings of the 32nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2013), pp. 297–308, [doi:10.1145/2463664.2463667](https://doi.org/10.1145/2463664.2463667) (constant-delay enumeration after linear preprocessing and linear-time counting for first-order queries on classes of bounded expansion, stated in the abstract).
