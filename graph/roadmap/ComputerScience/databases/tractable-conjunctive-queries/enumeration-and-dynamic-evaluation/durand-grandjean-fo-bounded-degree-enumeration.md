# Durand-Grandjean: first-order queries on bounded-degree structures in constant delay

On classes of relational structures of bounded degree, the answers to every first-order query can be enumerated with linear-time preprocessing and constant delay, so the query is evaluated in time linear in the input plus the output.

**Theorem (Durand and Grandjean, 2007; Kazana and Segoufin, 2011).** Work in the RAM model with uniform cost and registers of $O(\log n)$ bits for inputs of size $n$. A query $\varphi(\bar x)$ is *enumerable with preprocessing $p(n)$ and constant delay* on a class $\mathcal{C}$ if there is an algorithm that, given $\mathfrak{A} \in \mathcal{C}$ of size $n$, first runs a preprocessing phase of time $O(p(n))$ and then outputs the tuples of $\varphi(\mathfrak{A})$ one by one without repetition, followed by an end-of-enumeration signal, such that the time from the end of preprocessing to the first output (or to the end signal when $\varphi(\mathfrak{A})$ is empty), the time between consecutive outputs, and the time from the last output to the end signal are each bounded by a constant depending only on $\varphi$ and $\mathcal{C}$ (and on the further parameters named). Fix a finite relational signature $\sigma$ of maximal arity $r$ and $d \ge 1$, and let $\mathcal{C}_d$ be the class of finite $\sigma$-structures in which every element belongs to at most $d$ tuples (incidence degree at most $d$; for fixed $\sigma$ this is equivalent, up to a function of $d$ and $\sigma$, to the Gaifman graph having degree bounded by a function of $d$). For every first-order formula $\varphi(\bar x)$:

1. $\varphi$ is enumerable on $\mathcal{C}_d$ with linear preprocessing and constant delay; hence $\varphi(\mathfrak{A})$ is computed in total time $f(\lvert \varphi \rvert, d, \sigma) \cdot (\lvert \mathfrak{A} \rvert + \lvert \varphi(\mathfrak{A}) \rvert)$ and space $g(\lvert \varphi \rvert, d, \sigma) \cdot \lvert \mathfrak{A} \rvert$ for computable functions $f, g$;
2. (Kazana and Segoufin) for fixed $d$ and $\sigma$, the preprocessing and delay constants can be taken triply exponential in $\lvert \varphi \rvert$, so that the total evaluation time is triply exponential in the size of the formula, matching the best known evaluation algorithms.

## Expansion

Durand and Grandjean do not use Hanf's technique: they interpret the degree-bounded structure in a structure with finitely many unary functions and apply a quantifier elimination procedure that turns $\varphi$, over a linear-time computable expansion, into a quantifier-free formula with disequalities, whose answers are enumerated by skip pointers precomputed in linear time, so that non-answers are jumped over in constant time and emptiness is detected at the end of preprocessing. Kazana and Segoufin give a different proof via Gaifman's locality theorem: answers are combinations of local neighbourhood types, computed in linear time, and tuples whose components are far apart are enumerated by organizing, for each type, the elements and their bounded neighbourhoods; tracking the size of the Gaifman normal form gives constants triply exponential in $\lvert \varphi \rvert$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bounded-degree structures, incidence and Gaifman degree, and Gaifman locality of first-order logic.
- Quantifier elimination for first-order queries over structures of unary functions with disequalities.
- Constant-delay enumeration data structures (skip pointers) built in linear time, including first-output and end-of-enumeration bounds.

## Depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Proof depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Sources

- A. Durand and E. Grandjean, "First-order queries on structures of bounded degree are computable with constant delay", ACM Transactions on Computational Logic 8(4) (2007), Article 21, [doi:10.1145/1276920.1276923](https://doi.org/10.1145/1276920.1276923) (main theorem placing first-order queries on degree-bounded structures in Constant-Delay_lin).
- W. Kazana and L. Segoufin, "First-order query evaluation on structures of bounded degree", Logical Methods in Computer Science 7(2) (2011), Paper 20, [doi:10.2168/LMCS-7(2:20)2011](https://doi.org/10.2168/LMCS-7%282:20%292011) (a locality-based proof of the enumeration result with constants triply exponential in the formula, stated in the abstract).
