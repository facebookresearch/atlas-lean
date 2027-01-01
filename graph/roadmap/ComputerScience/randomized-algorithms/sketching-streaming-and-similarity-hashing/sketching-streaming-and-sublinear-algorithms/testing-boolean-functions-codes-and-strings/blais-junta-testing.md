# Blais: testing juntas nearly optimally

Blais showed that whether a Boolean function on $n$ variables depends on at most $k$ of them can be tested with $O(k \log k + k/\varepsilon)$ adaptive queries, a bound independent of $n$.

**Theorem (Blais, 2009).** A function $f \colon \{0,1\}^n \to \{0,1\}$ is a *$k$-junta* if there is $J \subseteq [n]$ with $|J| \le k$ such that $f(x)$ depends only on $(x_j)_{j \in J}$; $f$ is *$\varepsilon$-far* from $k$-juntas if it differs from every $k$-junta on at least $\varepsilon 2^n$ inputs. There is a randomized algorithm that, given query access to $f$ and parameters $k \ge 1$ and $\varepsilon \in (0, 1)$, makes

$$
O\Bigl(k \log k + \frac{k}{\varepsilon}\Bigr)
$$

adaptive queries, accepts every $k$-junta with probability $1$, and rejects with probability at least $2/3$ every $f$ that is $\varepsilon$-far from all $k$-juntas. The number of queries does not depend on $n$. (If $k \ge n$ every function is a $k$-junta and the problem is trivial.)

## Expansion

The coordinates are randomly partitioned into $s = \Theta(k^2)$ blocks. The tester repeatedly picks a uniformly random input $x$ and a random subset of the blocks not yet known to be relevant, and queries $f(x)$ and $f(y)$, where $y$ re-randomizes the coordinates in those blocks; if the values differ, a binary search over the re-randomized blocks finds a relevant block with $O(\log k)$ queries. It rejects as soon as more than $k$ relevant blocks are found, which never happens for a $k$-junta (perfect completeness). The analysis uses the Efron–Stein decomposition and the influence of sets of coordinates: if $f$ is $\varepsilon$-far from $k$-juntas, then with high probability over the partition, the union of any $k$ blocks leaves the remaining blocks with total influence $\Omega(\varepsilon)$, so each round finds a new relevant block with probability $\Omega(\varepsilon)$; $O(k/\varepsilon)$ rounds and $O(k)$ binary searches give the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- The Efron–Stein decomposition and the influence of a set of coordinates, with monotonicity and subadditivity properties.
- Random partitions of the coordinates into $\Theta(k^2)$ blocks, which separate the relevant coordinates of a junta with high probability.
- Binary search over a set of blocks to locate a relevant block with $O(\log k)$ queries.

## Depends on

None.

## Proof depends on

- [Total influence on the Boolean cube](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-total-influence.md)

## Sources

- E. Blais, “Testing juntas nearly optimally”, *Proceedings of the 41st Annual ACM Symposium on Theory of Computing (STOC 2009)* (2009), 151–158, [doi:10.1145/1536414.1536437](https://doi.org/10.1145/1536414.1536437) (main theorem).
