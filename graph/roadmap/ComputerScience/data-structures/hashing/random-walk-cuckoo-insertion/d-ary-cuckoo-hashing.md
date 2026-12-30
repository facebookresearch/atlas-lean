# d-ary cuckoo hashing and its hashing graph

Let $X \subseteq U$ be a finite set of keys in an arbitrary universe $U$, $Y$ a nonempty finite table of slots, $d \ge 2$, and $h = (h_1, \dots, h_d)$ any tuple of hash functions $h_i : U \to Y$ (no load-factor or random hash-law assumption is needed for the deterministic specification below). The *hashing graph* is the graph on the disjoint union of $X$ and $Y$ in which a key $x$ and a slot $y$ are adjacent exactly when $h_i(x) = y$ for some $i$, with no edges between two keys or between two slots. A *valid assignment* is an injective map $a : X \to Y$ with $a(x) \in \{h_1(x), \dots, h_d(x)\}$ for every $x$. A slot array stores the keys of an assignment $a$ when slot $y$ holds $k$ exactly when $a(x) = y$ for the key $x = k$ of $X$. A query for a key $k$ examines the slots $h_1(k), \dots, h_d(k)$ in order and stops at the first one holding $k$; it returns that slot, if any, and the number of slots examined. A deletion queries and then clears the slot found, if any. In the unit-cost model, a query is charged $d$ for the hash evaluations plus $2$ for each slot examined, and a deletion is charged $d$ plus $2$ for each slot examined plus $1$ for the write when a slot is found.

Then:

1. The hashing graph is bipartite between the keys and the slots, and a key $x$ is adjacent to a slot $y$ exactly when $h_i(x) = y$ for some $i$.
2. A valid assignment exists if and only if the hashing graph has a matching that saturates $X$, and a map $a : X \to Y$ is a valid assignment if and only if the hashing graph has a matching in which every key $x$ is matched to the slot $a(x)$.
3. Every query examines at most $d$ slots and is charged at most $d + 2d = 3d$, and every deletion is charged at most $4d$, whatever the slot array and the key, so queries and deletions take $O(d)$ worst-case time.
4. If $a$ is a valid assignment and the slot array stores the keys of $a$, then for every key $k$ of the universe the query for $k$ finds a slot if and only if $k \in X$, and the deletion of $k$ sets the slots holding $k$ to empty and leaves every other slot unchanged; in particular, if $k \notin X$ the table is unchanged.

Fotakis et al. (2005), Pagh and Rodler (2004), and Bell and Frieze (2024) work with random independent uniform hash functions and load factor $c = n / m$; the deterministic specification for arbitrary hash functions $h$ is derived here.

## Sources

- Dimitris Fotakis, Rasmus Pagh, Peter Sanders, Paul Spirakis, "Space Efficient Hash Tables with Worst Case Constant Access Time", Theory of Computing Systems 38(2) (2005).
- Rasmus Pagh, Flemming Friche Rodler, "Cuckoo Hashing", Journal of Algorithms 51(2) (2004).
- Tolson Bell, Alan Frieze, "O(1) Insertion for Random Walk d-ary Cuckoo Hashing up to the Load Threshold", FOCS (2024), arXiv:2401.14394.
