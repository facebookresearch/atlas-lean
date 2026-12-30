# Support in a Boolean capacity inequality

Let $n\ge 1$ be an integer, let $c$ be an integer with $0\le c\le n$, and let $A_1,\dots,A_n$ be Boolean variables with nonempty current domains $E_i\subseteq\{0,1\}$. Let $F=\{i:E_i=\{1\}\}$. For an index $j$ and $a\in E_j$, a support for $A_j=a$ is a tuple with that coordinate, all coordinates in their respective domains, and sum at most $c$.

**Lemma.** For every $1\le j\le n$ and every $a\in E_j$, the value $a$ has a support if and only if $|F\setminus\{j\}|+a\le c$. In particular, the inequality has no solution if $|F|>c$; when $|F|=c$, the only supported value at every index outside $F$ is $0$.

## Proof depends on

- [Generalized arc consistency](../generalized-arc-consistency.md): relates the support test to domain propagation.
- [Bounds consistency and range consistency](../bounds-and-range-consistency.md): relates the same support test to bounds propagation on Booleans.

## Expansion

Every tuple with $A_j=a$ has sum at least $|F\setminus\{j\}|+a$, because the coordinates in $F$ other than $j$ must be one. The lower bound is attained by taking $A_i=\min E_i$ for all $i\ne j$. This proves the support test. Every value of a nonempty Boolean domain is an endpoint, and its integer hull contains no additional values. Consequently domain consistency and bounds consistency enforce exactly the same test on this inequality.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper, and T. Walsh, “Decompositions of All Different, Global Cardinality and Related Constraints,” [IJCAI 2009](https://www.ijcai.org/proceedings/2009/77), pp. 419–424. [arXiv:0905.3755v1](https://arxiv.org/pdf/0905.3755v1), §3, equation (2), the tight-capacity step in the proof of Theorem 1, and the equivalence of bounds and domain consistency in the proof of Theorem 2 (PDF pp. 2–3).
