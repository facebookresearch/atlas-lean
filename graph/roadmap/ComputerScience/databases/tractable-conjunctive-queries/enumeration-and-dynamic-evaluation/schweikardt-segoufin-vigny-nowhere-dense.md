# Schweikardt-Segoufin-Vigny: enumeration of first-order queries on nowhere dense classes

On every nowhere dense class of databases, the answers to a first-order query can be enumerated with constant delay after pseudo-linear preprocessing, and a given tuple can be tested for membership in constant time.

**Theorem (Schweikardt, Segoufin and Vigny, 2022).** Work in the RAM model with uniform cost and registers of $O(\log n)$ bits for inputs of size $n$. A query $\varphi(\bar x)$ is *enumerable with preprocessing $p(n)$ and constant delay* on a class $\mathcal{C}$ if there is an algorithm that, given $\mathfrak{A} \in \mathcal{C}$ of size $n$, first runs a preprocessing phase of time $O(p(n))$ and then outputs the tuples of $\varphi(\mathfrak{A})$ one by one without repetition, followed by an end-of-enumeration signal, such that the time from the end of preprocessing to the first output (or to the end signal when $\varphi(\mathfrak{A})$ is empty), the time between consecutive outputs, and the time from the last output to the end signal are each bounded by a constant depending only on $\varphi$ and $\mathcal{C}$ (and on the further parameters named). Let $\mathcal{C}$ be a nowhere dense class of finite relational structures over a fixed signature (their Gaifman graphs form a nowhere dense class), assumed effectively nowhere dense as in the paper. For every first-order formula $\varphi(\bar x)$ and every $\varepsilon > 0$ there is an algorithm that, given $\mathfrak{A} \in \mathcal{C}$ of size $n$, performs a preprocessing in time $O(n^{1+\varepsilon})$ after which:

1. the tuples of $\varphi(\mathfrak{A})$ can be enumerated in the above sense with delays bounded by a constant depending only on $\varphi$, $\varepsilon$ and $\mathcal{C}$;
2. given a tuple $\bar a$, whether $\bar a \in \varphi(\mathfrak{A})$ can be decided in constant time.

## Expansion

The proof builds on the Grohe–Kreutzer–Siebertz model-checking algorithm for nowhere dense classes, which uses the splitter game and sparse neighbourhood covers computable in pseudo-linear time. Using Gaifman locality, a query is decomposed into local types of the components of the tuples; neighbourhood covers of bounded radius with small degree let one store, for each element, short lists of candidate partners, and a careful bookkeeping of which combinations are far apart allows skipping non-answers in constant time.

Key unstated prerequisites needed before this node is ready for formalization:

- Nowhere dense classes, the splitter game and sparse neighbourhood covers.
- Gaifman locality and the decomposition of first-order queries into local types.
- The pseudo-linear model-checking algorithm for first-order logic on nowhere dense classes.

## Depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Proof depends on

- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)
- [Kazana-Segoufin: first-order enumeration on classes of bounded expansion](kazana-segoufin-bounded-expansion-enumeration.md)

## Sources

- N. Schweikardt, L. Segoufin and A. Vigny, "Enumeration for FO queries over nowhere dense graphs", Journal of the ACM 69(3) (2022), Article 22, [doi:10.1145/3517035](https://doi.org/10.1145/3517035) (constant-delay enumeration and constant-time testing after pseudo-linear preprocessing on nowhere dense classes, stated in the abstract).
