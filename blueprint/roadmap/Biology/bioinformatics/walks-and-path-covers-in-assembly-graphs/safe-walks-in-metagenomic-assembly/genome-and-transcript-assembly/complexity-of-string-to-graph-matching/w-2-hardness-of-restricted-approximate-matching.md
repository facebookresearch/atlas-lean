# W[2]-hardness of restricted approximate matching

This page is about the parameterized complexity of String to Graph Restricted Approximate Matching, where substitutions are allowed only in the graph labels. The parameter is the number of substitutions, and the graph is almost acyclic.

**Problem.** A *labeled graph* $G=(V,E,\sigma)$ is a directed graph with a labeling $\sigma:V\to\Sigma^*$ of its vertices by strings over an alphabet $\Sigma$. A *path* $p=v_1v_2\cdots v_z$ follows edges of $G$ and **need not be simple**: it may visit a vertex more than once. It spells $\sigma(p)=\sigma(v_1)\sigma(v_2)\cdots\sigma(v_z)$. An *edit operation* (substitution) on a string replaces the symbol at one position by a different symbol of $\Sigma$. An edit operation of $G$ is an edit operation of a label $\sigma(v)$. Edits of $G$ act on the labels themselves, so every visit of a path to $v$ reads the same edited label $\sigma(v)$. A path $p$ is a *restricted approximate matching* of a query string $s$ if, after $k\ge0$ edit operations of labels of $G$ only, $\sigma(p)=s$. It then requires $k$ edit operations. Given $G$ and $s$, **String to Graph Restricted Approximate Matching** asks for a restricted approximate matching of $s$ that requires the minimum number of edit operations. Here the parameter is this number of substitutions.

A directed graph has **distance one from a DAG** (directed acyclic graph) if removing a single vertex leaves a directed acyclic graph. A parameterized problem is *W[2]-hard* if every problem of the class W[2], the second level of the W-hierarchy of parameterized complexity, reduces to it by a parameterized reduction.

**Theorem.** Restricted Approximate Matching is W[2]-hard parameterized by the number of substitutions, even when the graph is at distance one from a DAG.

## Expansion

The W[2]-hardness reduction is from Minimum Set Cover, and the number of substitutions corresponds to the number of chosen sets.

## Sources

- R. Dondi, G. Mauri, I. Zoppis, "Complexity Issues of String to Graph Approximate Matching", arXiv:2001.01961 (2020), Section 4, Theorem 4 (distance one from a DAG by Lemma 3), <https://doi.org/10.48550/arXiv.2001.01961>.
