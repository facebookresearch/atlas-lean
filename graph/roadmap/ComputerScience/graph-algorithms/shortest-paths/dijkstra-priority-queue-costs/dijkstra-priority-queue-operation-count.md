# Dijkstra's algorithm in priority-queue operations

Let $G$ be a directed graph on the vertices $0, \dots, n-1$, given by a complete enumeration of its vertices without duplicates and, for each vertex $u$, an ordered list of out-neighbors in which entries may repeat and loops may occur. Let $m$ be the total number of adjacency entries, counted with multiplicity. Fix natural-number weights $w(u, v)$ and a source $s$. Take an indexed minimum-priority queue on the vertices with keys in $\mathbb N \cup \{\infty\}$ whose three [queue calls](queue-calls.md) are [valid](valid.md), starting from an empty queue: no vertex is present in the initial queue; insertion of an absent vertex succeeds and stores the given key; extract-min on a nonempty queue succeeds, returns a vertex whose stored key is minimum together with that key, and removes this vertex; and a strict decrease of the key of a present vertex to a natural number succeeds and stores the new key. Each call leaves the presence and the keys of all other vertices unchanged.

[Dijkstra's algorithm as a client of that queue](run-with-queue.md) does the following:

- it inserts every vertex, with key $0$ for $s$ and $\infty$ otherwise;
- it then performs $n$ rounds;
- in each round it extracts a minimum, marks it settled, and scans its adjacency list;
- if the extracted vertex $u$ has a finite key $d$, a scanned neighbor $v$ that is unsettled and whose table entry is larger than $d + w(u, v)$ gets the smaller value $d + w(u, v)$, by a strict decrease in the queue and in the table; all other entries cause no decrease. For a finite extracted key, each scan also counts a table read and a weight lookup, also when the neighbor is already settled.

This run completes and returns a result whose [counts](counts.md) satisfy:

- exactly $n$ insertions and exactly $n$ extract-min operations;
- exactly $m$ scanned adjacency entries;
- at most $m$ decrease-key operations;
- at most $2n + 2m$ accesses to the table of tentative distances and settled flags;
- at most $2n + 2m$ accesses to the graph.

The table count does not include the final copy of the distances into the result. The bounds hold for every valid queue, independently of its implementation.

## Sources

- E. W. Dijkstra, "A Note on Two Problems in Connexion with Graphs", Numerische Mathematik 1, 1959.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms", 3rd ed., MIT Press, 2009, §24.3, pp. 658–659 and 661–662.
