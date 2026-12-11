# Unitig compaction of a set of DNA $k$-mers: partition, spelling and vertex savings

Let $K$ be a finite set of DNA words over $\{A, C, G, T\}$, all of length $k \ge 1$. In the de
Bruijn graph of $K$ there is an edge $u \to v$ between $u, v \in K$ when the last $k - 1$ letters
of $u$ are the first $k - 1$ letters of $v$; the edge is forced when $u$ has out-degree $1$ and
$v$ has in-degree $1$. A non-branching path is a nonempty list of pairwise distinct elements of
$K$ in which each element and the next form a forced edge, and a unitig is a non-branching path
that no element of $K$ extends, at either end, to a longer non-branching path. A unitig is
circular when its last and first elements also form a forced edge. The compacted vertices are
the unitigs, a circular one taken once, as its rotation that starts at its lexicographically
least element (with $A < C < G < T$). Then every element of $K$ lies in exactly one compacted
vertex; a unitig $P$ of $\ell$ elements spells (its first element followed by the last letter of
each later one) a string of $k + \ell - 1$ letters whose length-$k$ windows, in order, are $P$;
the number $V$ of compacted vertices satisfies $V \le |K|$ and $V + \sum_P (\ell_P - 1) = |K|$,
the sum running over the compacted vertices $P$, with $\ell_P$ the number of elements of $P$;
and $V < |K|$ exactly when some forced edge joins two distinct elements of $K$.

## Sources

- R. Chikhi, A. Limasset and P. Medvedev (2016), §3 (de Bruijn graph, unitigs, maximal unitigs, compactable strings) and §5, Lemma 2 (the maximal unitigs partition $K$, there for inputs without circular unitigs). The spelling and the partition with circular unitigs come from `compactedDeBruijn_properties`; the savings identity and the strictness criterion are derived here.
