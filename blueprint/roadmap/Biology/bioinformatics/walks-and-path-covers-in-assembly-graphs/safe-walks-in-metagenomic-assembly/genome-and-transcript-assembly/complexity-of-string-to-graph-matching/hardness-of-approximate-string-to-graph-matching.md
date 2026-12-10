# Hardness of approximate string-to-graph matching

This page is about the parameterized complexity and the approximability of String to Graph Approximate Matching. In this problem, symbol substitutions are allowed both in the vertex labels of a directed graph and in the query string, and the number of substitutions is the parameter.

**Problem.** A *labeled graph* $G=(V,E,\sigma)$ is a directed graph with a labeling $\sigma:V\to\Sigma^*$ of its vertices by strings over an alphabet $\Sigma$. A *path* $p=v_1v_2\cdots v_z$ follows edges of $G$ and **need not be simple**: it may visit a vertex more than once. It spells $\sigma(p)=\sigma(v_1)\sigma(v_2)\cdots\sigma(v_z)$. An *edit operation* (substitution) on a string replaces the symbol at one position by a different symbol of $\Sigma$. An edit operation of $G$ is an edit operation of a label $\sigma(v)$. Edits of $G$ act on the labels themselves, so every visit of a path to $v$ reads the same edited label $\sigma(v)$. A path $p$ is an *approximate matching* of a query string $s$ if, after $k_1\ge0$ edit operations of labels of $G$, $\sigma(p)=s'$ for a string $s'$ obtained from $s$ by $k_2\ge0$ edit operations. It requires $k=k_1+k_2$ edits. Given $G$ and $s$, **String to Graph Approximate Matching** asks for an approximate matching of $s$ that requires the minimum number of edit operations. Here the parameter is this number of substitutions.

A directed graph has **distance one from a DAG** (directed acyclic graph) if removing a single vertex leaves a directed acyclic graph. A parameterized problem is *W[2]-hard* if every problem of the class W[2], the second level of the W-hierarchy of parameterized complexity, reduces to it by a parameterized reduction. $|V|$ is the number of vertices of $G$, and $|s|$ is the length of $s$. An *approximation within factor* $\alpha$ is a polynomial-time algorithm that returns an approximate matching requiring at most $\alpha$ times the minimum number of edits. A factor $\Omega(f)$ is at least $c\,f$ for some constant $c>0$. P and NP are the classes of decision problems that can be solved, respectively verified, in polynomial time.

**Theorem.** Approximate Matching (substitutions on both sides) is W[2]-hard parameterized by the number of substitutions, even at distance one from a DAG, and cannot be approximated within factors $\Omega(\log|V|)$ or $\Omega(\log|s|)$ unless P = NP.

## Expansion

The W[2]-hardness reduction is from Minimum Set Cover, and the number of substitutions corresponds to the number of chosen sets. The approximation lower bounds inherit Set Cover's logarithmic inapproximability.

## Sources

- R. Dondi, G. Mauri, I. Zoppis, "Complexity Issues of String to Graph Approximate Matching", arXiv:2001.01961 (2020), Section 4, Theorem 5, <https://doi.org/10.48550/arXiv.2001.01961>.
