# Kirsch–Mitzenmacher–Wieder: cuckoo hashing with a stash

Kirsch, Mitzenmacher and Wieder showed that adding a constant-size stash to cuckoo hashing reduces the failure probability of inserting $n$ keys from order $1/n$ to order $n^{-(s+1)}$, where $s$ is the stash size, keeping constant worst-case lookups.

**Theorem (Kirsch–Mitzenmacher–Wieder, 2009).** Let $\varepsilon > 0$ and $s \ge 0$ be constants. Store $n$ keys in two tables of size $m = (1 + \varepsilon) n$ each using cuckoo hashing with two independent fully random hash functions, and additionally allow up to $s$ keys to be placed in an auxiliary stash when the cuckoo graph does not admit a valid placement. Then the probability that the $n$ keys cannot all be stored is $O\bigl(n^{-(s+1)}\bigr)$, compared with $\Theta(1/n)$ without a stash. A lookup inspects the two table cells and the stash, so it takes $O(1 + s)$ worst-case time.

## Expansion

Placement succeeds if and only if every connected component of the cuckoo graph (vertices are table cells, edges are keys) has at most one cycle, after removing the keys put in the stash. The stash is needed only when components have excess cycles, and the minimal number of keys whose removal leaves all components with at most one cycle equals the total excess. A first-moment calculation over small subgraphs of the random cuckoo graph shows that the total excess exceeds $s$ with probability $O(n^{-(s+1)})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Cuckoo hashing and the cuckoo graph with its acyclicity/unicyclicity criterion for successful insertion.
- First-moment bounds on small dense subgraphs of random multigraphs.
- Expected insertion time of cuckoo hashing below load $1/2$.

## Depends on

- [Cuckoo hash table](cuckoo-hashing/cuckoo-hashing.md)

## Proof depends on

- [Cuckoo hash table](cuckoo-hashing/cuckoo-hashing.md)
- [Cuckoo insertion succeeds without rehashing with high probability](cuckoo-hashing/cuckoo-insertion-succeeds-without-rehashing.md)

## Sources

- A. Kirsch, M. Mitzenmacher and U. Wieder, “More Robust Hashing: Cuckoo Hashing with a Stash”, *SIAM Journal on Computing* 39(4) (2009), 1543–1561, [doi:10.1137/080728743](https://doi.org/10.1137/080728743) (main theorem, stated in Section 1).
