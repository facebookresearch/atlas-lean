# Logarithmic degree lower bound for expanding abelian Cayley graphs

For every $\delta > 0$ there exists $c(\delta) > 0$ such that any finite abelian group $G$ of order $n \ge 2$ whose Cayley graph $\mathrm{Cay}(G, S)$ is a uniform vertex expander with parameter $\delta$ satisfies $|S| \ge c(\delta) \log_2 n$.

For every real $\delta > 0$, there exists a constant $c(\delta) > 0$ depending only on $\delta$ such that if $G$ is a finite abelian group of order $n = |G| \ge 2$ and $S \subseteq G \setminus \{1\}$ is a symmetric generating set such that $\mathrm{Cay}(G, S)$ is a uniform vertex expander with parameter $\delta$ (every subset $A \subseteq G$ of cardinality $|A| \le n / 2$ has external neighborhood of size at least $\delta |A|$), then

$$|S| \ge c(\delta) \log_2 n.$$

Writing $d = |S|$ and $D = \mathrm{diam}(\mathrm{Cay}(G, S))$, commutativity implies that every element of $G$ has the form $s_1^{a_1} \cdots s_d^{a_d}$ with $\sum_{i=1}^d |a_i| \le D$, whence $n \le 2^d \binom{D + d}{d}$. Because vertex expansion with parameter $\delta$ multiplies ball sizes by at least $1 + \delta$ up to size $n / 2$, the diameter satisfies $D \le c_0(\delta) \log_2 n$, which combined with the abelian ball bound forces $d \ge c(\delta) \log_2 n$. In particular, no sequence of finite abelian groups of unbounded order can form a bounded-degree family of vertex expanders.

## Depends on

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Uniform vertex expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-uniform-vertex-expander.md)

## Proof depends on

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Uniform vertex expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-uniform-vertex-expander.md)
- [Diameter and uniform eccentricity of a finite Cayley graph](../finite-cayley-and-schreier-graphs/cayley-graph-distance-and-word-length.md)

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures Algorithms 5(2) (1994), 271–284, Section 3.1, Proposition 3, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
- A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Birkhäuser (1994), Chapter 3, [DOI: 10.1007/978-3-0346-0332-4](https://doi.org/10.1007/978-3-0346-0332-4).
