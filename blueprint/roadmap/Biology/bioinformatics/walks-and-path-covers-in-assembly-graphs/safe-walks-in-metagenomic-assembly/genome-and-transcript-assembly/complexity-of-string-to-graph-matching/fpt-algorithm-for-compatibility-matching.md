# FPT algorithm for compatibility matching

This page is about an exact algorithm for String to Graph Compatibility Matching when every vertex label is a single symbol. It asks how the running time depends on the length of the query string, which is used as the parameter.

**Problem.** A *labeled graph* $G=(V,E,\sigma)$ is a directed graph with a labeling $\sigma:V\to\Sigma^*$ of its vertices by strings over an alphabet $\Sigma$. *Length-one labels* means $|\sigma(v)|=1$ for every vertex $v$. A *path* $p=v_1v_2\cdots v_z$ follows edges of $G$ and **need not be simple**: it may visit a vertex more than once. It spells $\sigma(p)=\sigma(v_1)\sigma(v_2)\cdots\sigma(v_z)$. An *edit operation* (substitution) on a string replaces the symbol at one position by a different symbol of $\Sigma$. An edit operation of $G$ is an edit operation of a label $\sigma(v)$. Edits of $G$ act on the labels themselves, so every visit of a path to $v$ reads the same edited label $\sigma(v)$. A path $p$ is a *restricted approximate matching* of a query string $s$ if, after $k\ge0$ edit operations of labels of $G$ only, $\sigma(p)=s$. Given $G$ and $s$, **String to Graph Compatibility Matching** (decision) asks: is there a path *compatible* with $s$, i.e. a restricted approximate matching of $s$ with any number of edit operations of graph labels?

$|s|$ is the length of $s$, and $|V|$ is the number of vertices of $G$. A problem parameterized by $t$ is *fixed-parameter tractable* if it can be decided in time $f(t)$ times a polynomial in the input size, for some computable function $f$. $O(\cdot)$ is the usual asymptotic upper bound.

**Theorem.** With length-one labels, Compatibility Matching parameterized by $|s|$ is fixed-parameter tractable: it can be decided in time $2^{O(|s|)}\,O(|s|^{|s|+1}|V|^2\log|V|)$.

## Expansion

Compatibility asks for a path whose spelled length fits $s$ exactly, because substitutions on graph labels cannot change lengths. They can fix any mismatch, except that a vertex visited twice must read the same edited label both times. The FPT algorithm uses color coding. A compatible path visits a set $V(p)$ of $k\le|s|$ distinct vertices, and a perfect hash family colors $V(p)$ with $k$ distinct colors. A guessed map from colors to symbols forces all visits to a vertex to read the same symbol. Dynamic programming over positions of $s$ and end vertices then decides whether such a (not necessarily simple) path exists.

## Sources

- R. Dondi, G. Mauri, I. Zoppis, "Complexity Issues of String to Graph Approximate Matching", arXiv:2001.01961 (2020), Section 5, Theorem 6, <https://doi.org/10.48550/arXiv.2001.01961>.
