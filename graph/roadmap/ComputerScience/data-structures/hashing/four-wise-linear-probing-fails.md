# Pătraşcu–Thorup: 4-wise independence does not suffice for linear probing

Pătraşcu and Thorup showed that for every key set and every query key outside the set there is a 4-wise independent hash function under which searching the query key in a linear probing table of load one half takes logarithmic expected time, so the 5-wise independence of Pagh, Pagh and Ružić cannot be weakened.

**Theorem (Pătraşcu–Thorup, 2010/2015).** A random hash function $h : [u] \to [t]$, where $[s] = \{0, \dots, s-1\}$, is *$k$-independent* if $h(x)$ is uniform on $[t]$ for every $x$ and $h(x_1), \dots, h(x_k)$ are independent for all distinct $x_1, \dots, x_k$. In linear probing with table size $t$, a key $x$ is inserted at the first free cell among $h(x), h(x) + 1, \dots$ (indices modulo $t$), and a search for $x$ scans from $h(x)$ until it finds $x$ or an empty cell; its cost is the number of cells scanned. For every $n\ge1$ and every set $S$ of $n$ keys together with a query key $q \notin S$ (from a universe large enough to contain them), there is a $4$-independent random hash function $h$ such that, after the keys of $S$ are inserted into a linear probing table of size $t = 2n$ using $h$, the expected cost of searching $q$ is $\Omega(\log n)$, the expectation being over the choice of $h$. By contrast, the source records that with every $4$-independent hash function the expected total cost of inserting $n$ keys into such a table is $\Theta(n)$, so the lower bound concerns a designated query, not the average insertion. Together with the theorem of Pagh, Pagh and Ružić that $5$-independence gives constant expected cost for every operation at every load bounded away from $1$, this shows that $5$ is the least $k$ for which $k$-independence alone guarantees constant expected search time.

## Expansion

The proof constructs a *fully symmetric* random hash function on a hierarchy of dyadic intervals of the table, considering levels $\ell$ with $\tfrac{2}{3} \lg t \le \ell \le \tfrac{5}{6} \lg t$. At each node of the hierarchy, the keys assigned to it are distributed between its two halves by randomly mixing a balanced strategy with strategies that send many keys to one half, so that some intervals receive more keys than cells. A fully symmetric distribution is $k$-independent exactly when its symmetric probabilities $p_i$ equal $2^{-i}$ for $i = 2, \dots, k$, and the mixing weights are chosen to satisfy this for $k = 4$. An interval of length $d$ that receives $d + \Delta$ keys with $\Delta = \Omega(d)$, split symmetrically between its halves, forces expected search cost $\Omega(\Delta)$ for a query hashed uniformly into it; summing the contributions of the $\Omega(\log n)$ levels on the path of the query gives $\Omega(\log n)$. For nonpowers of two, use a dyadic subinterval of comparable length and take account of padding when extending the distribution to the actual table; the dyadic calculation alone treats powers of two.

Key unstated prerequisites needed before this node is ready for formalization:

- $k$-independent hash functions, linear probing and the cost of a search in terms of overflowing intervals.
- Fully symmetric distributions on dyadic hierarchies and the criterion that they are $k$-independent iff $p_i = 2^{-i}$ for $2 \le i \le k$.
- The overflow lemma: $d + \Delta$ keys in an interval of length $d$, with $\Delta = \Omega(d)$ and symmetric halves, give expected query cost $\Omega(\Delta)$.

## Depends on

- [Linear-probing probe sequence](open-addressing/linear-probe.md)
- [Pagh–Pagh–Ružić: linear probing with 5-wise independence](five-wise-linear-probing.md)

## Proof depends on

- [Linear-probing probe sequence](open-addressing/linear-probe.md)
- [Pagh–Pagh–Ružić: linear probing with 5-wise independence](five-wise-linear-probing.md)

## Sources

- M. Pătraşcu and M. Thorup, “On the k-Independence Required by Linear Probing and Minwise Independence”, *ACM Transactions on Algorithms* 12(1) (2015), 1–27, [doi:10.1145/2716317](https://doi.org/10.1145/2716317) (Theorem 8 for the $\Omega(\log n)$ query lower bound with table size $t = 2n$, and Table 1 for the $\Theta(n)$ construction time with $4$-independence, in the author version [https://arxiv.org/abs/1302.5127](https://arxiv.org/abs/1302.5127)).
