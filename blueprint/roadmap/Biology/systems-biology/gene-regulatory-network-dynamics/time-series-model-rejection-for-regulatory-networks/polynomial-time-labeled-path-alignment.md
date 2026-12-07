# Polynomial-time labeled path alignment

Two finite graphs whose vertices and edges carry labels are compared through a relation between their label sets. The question is whether one can decide efficiently that some path of one graph has a label sequence matching that of some path of the other; the source uses this to compare pattern graphs with search graphs.

**Setting.** A *labeled directed graph* $G = (V, E, \Sigma, \ell)$ is a finite directed graph with vertex set $V$ and edge set $E \subseteq V \times V$, together with a finite set $\Sigma$ of labels and a labeling function $\ell : V \cup E \to \Sigma$. A path of $G$ from $s$ to $t$ is a sequence of vertices $(s = v_1, \dots, v_n = t)$ such that each $(v_i, v_{i+1})$ is in $E$; this edge is written $v_iv_{i+1}$. Let $G' = (V', E', \Sigma', \ell')$ be a second labeled directed graph and let $\sim$ be a relation between $\Sigma$ and $\Sigma'$; labels $a \in \Sigma$ and $b \in \Sigma'$ *match* if $a \sim b$. Two label sequences *match entrywise* if they have the same length and, for each $i$, their $i$-th entries match. A path $p = (v_1, \dots, v_n)$ of $G$ *matches* a path $p' = (v'_1, \dots, v'_m)$ of $G'$ if $n = m$ and the label sequences $(\ell(v_1), \ell(v_1v_2), \ell(v_2), \dots, \ell(v_n))$ and $(\ell'(v'_1), \ell'(v'_1v'_2), \dots, \ell'(v'_n))$ match entrywise. The *alignment graph* is the subgraph of the product graph $G \times G'$ whose vertices are the pairs $(v, v') \in V \times V'$ with matching labels and whose edges are the pairs of edges $(e, e') \in E \times E'$ with matching labels; it has at most $|V||V'|$ vertices and $|E||E'|$ edges. Polynomial time means time bounded by a polynomial in $|V|$, $|E|$, $|V'|$ and $|E'|$.

**Theorem.** Let $G = (V, E, \Sigma, \ell)$ and $G' = (V', E', \Sigma', \ell')$ be finite labeled directed graphs, and let $\sim$ be a relation between $\Sigma$ and $\Sigma'$ whose membership can be checked in constant time. For given $s, t \in V$ and $s', t' \in V'$, whether some path of $G$ from $s$ to $t$ matches some path of $G'$ from $s'$ to $t'$ can be decided in polynomial time, by reachability in a product (alignment) graph that can be built in $O(|V||V'| + |E||E'|)$ time; the same holds when $s', t'$ range over all of $V'$.

## Expansion

Matching reduces to a graph alignment problem, solved by searching for a path in the product of the two labeled graphs.

This result is what the source applies to pattern graphs and search graphs, with its *extremal-event matching relation* on their labels. Its no-false-negatives theorem says that if a system compatible with the model, extrema-pattern-matchable with respect to the cubical decomposition (its Definitions 3.5–3.6), has a domain-wall trajectory whose sequence of extremal events is a linear extension of $P$, then some root-to-leaf path of the pattern graph matches some path of the search graph; so if no matching pair exists, the model is rejected at that parameter region. That theorem needs the source's constructions of the two labeled graphs and is not part of this statement.

## Sources

- Bree Cummins, Tomas Gedeon, Shaun Harker and Konstantin Mischaikow, "Model Rejection and Parameter Reduction via Time Series", SIAM Journal on Applied Dynamical Systems 17 (2018), 1589–1616, <https://doi.org/10.1137/17m1134548>; numbering as in arXiv:1706.04234: Theorem 2.10.
