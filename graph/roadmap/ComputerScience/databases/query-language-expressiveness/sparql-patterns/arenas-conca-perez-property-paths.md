# Arenas-Conca-Perez: counting under SPARQL 1.1 property-path semantics is intractable

Under the November 2011 draft semantics of SPARQL 1.1 property paths, which count via a node-repetition-avoiding procedure, computing a multiplicity is #P-complete in data complexity and not in #P in combined complexity; existential evaluation is linear in graph and path size.

**Theorem (Arenas, Conca and Pérez, 2012).** Property paths are built from IRIs $c$ by alternation $p_1 \mid p_2$, concatenation $p_1 / p_2$ and star $p_1^{*}$. For an RDF graph $G$ and a property-path triple $(u, p, v)$, the draft semantics assigns to each solution mapping $\mu$ a multiplicity $\mathrm{card}$, defined recursively: for an IRI it is that of the triple pattern; for $p_1 \mid p_2$ the multiplicities of $(u, p_1, v)$ and $(u, p_2, v)$ are added; for $p_1 / p_2$ one sums, over the intermediate value of a fresh variable, the products of the multiplicities of $(u, p_1, ?X)$ and $(?X, p_2, v)$; and for $p_1^{*}$ the multiplicity of $(a, p_1^{*}, b)$ is $\mathrm{COUNT}(a, p_1, b, G)$, the number of occurrences of $b$ in the list $\mathit{Result}$ produced by the draft's procedure $\mathrm{ALP}(a, p_1, \mathit{Result}, \mathit{Visited}, G)$ called with an empty list and an empty set. $\mathrm{ALP}(a, p_1, \dots)$ returns at once if $a \in \mathit{Visited}$; otherwise it adds $a$ to $\mathit{Visited}$ and appends $a$ to $\mathit{Result}$, evaluates $(a, p_1, ?X)$, and for each answer $c'$, listed as many times as its multiplicity, calls $\mathrm{ALP}(c', p_1, \dots)$, then removes $a$ from $\mathit{Visited}$. In particular $a$ itself is counted once in $\mathrm{COUNT}(a, p_1, a, G)$ through the length-zero path, and a node already on the current sequence is never re-entered. $\mathrm{CountW3C}$ is the problem: given $G$, a property path $p$ and IRIs $a, b$, output $\mathrm{card}[\![ (a, p, b) ]\!]_G(\mu_\emptyset)$; $\mathrm{CountW3C}(p)$ is the same problem for a fixed $p$. Then:

1. (Theorem 5.1.) For every property path $p$, $\mathrm{CountW3C}(p)$ is in $\#\mathsf{P}$, and for every IRI $c$, $\mathrm{CountW3C}(c^{*})$ is $\#\mathsf{P}$-complete.
2. (Lemma 5.2.) Fix an IRI $c$ and pairwise distinct IRIs $a_1, a_2, \dots$ different from $c$. For $n \ge 2$ let $\mathrm{clique}(n) = \{(a_i, c, a_j) : 1 \le i \ne j \le n\}$ and $\mathrm{CountClique}(p, n) = \mathrm{card}[\![ (a_1, p, a_n) ]\!]_{\mathrm{clique}(n)}(\mu_\emptyset)$. For every property path $p$ and every $n \ge 2$,

$$
\mathrm{CountClique}(p^{*}, n) = \sum_{k=1}^{n-1} \frac{(n-2)!}{(n-k-1)!}\, \mathrm{CountClique}(p, n)^{k}.
$$

3. (Lemma 5.3.) With $p_0 = c$ and $p_{s+1} = p_s^{*}$, for all $n \ge 2$ and $s \ge 1$, $\mathrm{CountClique}(p_s, n) \ge ((n-2)!)^{(n-1)^{s-1}}$.
4. (Theorem 5.4.) $\mathrm{CountW3C}$ is in $\#\mathsf{EXP}$ and not in $\#\mathsf{P}$.
5. (Proposition 7.1, Theorem 7.2, Theorem 7.3.) Under the existential path semantics, where $(a, b)$ is an answer to $(?x, p, ?y)$ exactly when some path from $a$ to $b$ in $G$ spells a word of the regular language of $p$, deciding whether $(a, b)$ is an answer takes time $O(\lvert G \rvert \cdot \lvert p \rvert)$; the draft semantics with duplicates discarded has the same answers, so the same bound holds for it.

## Expansion

Lemma 5.2 counts the nonempty sequences $a_1 = x_0, x_1, \dots, x_k = a_n$ of pairwise distinct nodes that $\mathrm{ALP}$ explores, each step being weighted by the multiplicity of $p$ between consecutive nodes. By the symmetry of the clique that multiplicity is $\mathrm{CountClique}(p, n)$ for every ordered pair of distinct nodes, and there are $(n-2)!/(n-k-1)!$ ways to choose the ordered intermediate nodes. The length-zero path contributes nothing, since $a_1 \ne a_n$. Lemma 5.3 follows from the term $k = n - 1$ by induction on $s$.

Item 4: membership in $\#\mathsf{EXP}$ comes from the proof of item 1. For non-membership in $\#\mathsf{P}$, fix $n = 4$: the input $(\mathrm{clique}(4), p_s, a_1, a_4)$ has size $O(s)$, but its value is at least $2^{3^{s-1}}$ by Lemma 5.3, whereas a function in $\#\mathsf{P}$ on inputs of size $m$ is bounded by $2^{q(m)}$ for a polynomial $q$. For item 1, hardness of $c^{*}$ comes from counting simple paths between two nodes, since $\mathrm{ALP}$ on $c^{*}$ enumerates exactly the node-repetition-free $c$-paths from $a$. Item 5 is regular path query evaluation by reachability in the product of the graph with an automaton for $p$.

Key unstated prerequisites needed before this node is ready for formalization:

- The bag semantics of SPARQL graph patterns and property paths of the November 2011 draft, with the procedures $\mathrm{ALP}$ and $\mathrm{COUNT}$.
- $\#\mathsf{P}$-completeness of counting simple paths between two nodes, and the class $\#\mathsf{EXP}$.
- The counting identity of Lemma 5.2 on cliques and the resulting double-exponential lower bound.
- Regular path query evaluation in the product of the graph with a finite automaton for the property path.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Sources

- M. Arenas, S. Conca and J. Pérez, "Counting beyond a Yottabyte, or how SPARQL 1.1 property paths will prevent adoption of the standard", *Proceedings of the 21st International Conference on World Wide Web (WWW 2012)*, 629–638, [doi:10.1145/2187836.2187922](https://doi.org/10.1145/2187836.2187922); numbering as in the proceedings version, [https://archives.iw3c2.org/www2012/proceedings/proceedings/p629.pdf](https://archives.iw3c2.org/www2012/proceedings/proceedings/p629.pdf) (§4 and Figure 3 for the draft semantics with $\mathrm{ALP}$ and $\mathrm{COUNT}$; §5 for Theorem 5.1, Lemma 5.2, Lemma 5.3 with Table 7, and Theorem 5.4; §7 for Proposition 7.1, Theorem 7.2 and Theorem 7.3).
