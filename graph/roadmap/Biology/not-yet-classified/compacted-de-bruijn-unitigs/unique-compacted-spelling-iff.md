# Strings spelled by the compacted graph, each by exactly one walk with offsets

Let $K$ be a finite set of DNA words over $\{A, C, G, T\}$, all of length $k \ge 1$. In the de
Bruijn graph of $K$ there is an edge $u \to v$ between $u, v \in K$ when the last $k - 1$ letters
of $u$ are the first $k - 1$ letters of $v$, forced when $u$ has out-degree $1$ and $v$ has
in-degree $1$. The compacted vertices are the unitigs, the nonempty lists of pairwise distinct
elements of $K$, each element and the next forming a forced edge, that no element of $K$
extends, at either end, to a longer such list; a circular unitig (whose last and first elements
also form a forced edge) is taken once, as its rotation that starts at its lexicographically
least element (with $A < C < G < T$). Compacted vertices $P$ and $Q$ are joined by an edge
$P \to Q$ when the last element of $P$ and the first element of $Q$ form an edge. A compacted
walk with offsets is a nonempty list $P_1, \dots, P_m$ of compacted vertices, each joined by an
edge to the next, with natural numbers $a$ and $b$ such that $a$ is less than the number of
elements of $P_1$, $b$ less than that of $P_m$, and $a + b$ less than that of $P_1$ when
$m = 1$. It spells the following string: list the elements of $P_1, \dots, P_m$ in order,
remove the first $a$ and the last $b$ of them, and take the first remaining element followed by
the last letter of each later one. For every DNA string $s$, exactly one compacted walk with
offsets spells $s$ if and only if $s$ has at least $k$ letters and each of its substrings of
length $k$ lies in $K$.

## Sources

- R. Chikhi, A. Limasset and P. Medvedev (2016), §3 (the relation $u \to v$ and unitigs). The existence and uniqueness of the walk with offsets, for walks that start or end inside a unitig and for circular unitigs, are derived here from the walk correspondence of `compactedDeBruijn_properties`.
